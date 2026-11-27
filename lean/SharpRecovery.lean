import Std

namespace SharpRecovery

open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {Channel : Type v}

def errorBand (center tolerance value : R) : Prop :=
  center - tolerance ≤ value ∧ value ≤ center + tolerance

def compatible (prediction reading : Channel → R) (fault : Channel) (tolerance : R) : Prop :=
  ∀ index, index ≠ fault → errorBand (prediction index) tolerance (reading index)

theorem shared_strip {left right reading : Channel → R} {badLeft badRight : Channel}
    {tolerance : R} (leftFits : compatible left reading badLeft tolerance)
    (rightFits : compatible right reading badRight tolerance) {index : Channel}
    (goodLeft : index ≠ badLeft) (goodRight : index ≠ badRight) :
    errorBand (left index) (2 * tolerance) (right index) := by
  have first := leftFits index goodLeft
  have second := rightFits index goodRight
  simp only [errorBand] at *
  grind

theorem indistinguishable_iff {left right : Channel → R} {badLeft badRight : Channel}
    {tolerance : R} (positive : 0 ≤ tolerance) :
    (∃ reading, compatible left reading badLeft tolerance ∧ compatible right reading badRight tolerance) ↔
    ∀ index, index ≠ badLeft → index ≠ badRight → errorBand (left index) (2 * tolerance) (right index) := by
  constructor
  · intro existsReading
    obtain ⟨reading, leftFits, rightFits⟩ := existsReading
    intro index goodLeft goodRight
    exact shared_strip leftFits rightFits goodLeft goodRight
  · classical
    intro shared
    let reading := fun index => if index = badLeft then right index else
      if index = badRight then left index else (left index + right index) / 2
    refine ⟨reading, ?_, ?_⟩
    · intro index goodLeft
      by_cases alsoGood : index = badRight
      · simp only [reading, alsoGood, if_true, errorBand]
        grind
      · have strips := shared index goodLeft alsoGood
        simp only [errorBand] at strips
        simp only [reading, goodLeft, alsoGood, if_false, errorBand]
        grind
    · intro index goodRight
      by_cases alsoGood : index = badLeft
      · simp only [reading, alsoGood, if_true, errorBand]
        grind
      · have strips := shared index alsoGood goodRight
        simp only [errorBand] at strips
        simp only [reading, goodRight, alsoGood, if_false, errorBand]
        grind

theorem midpoint_upper {low high value radius : R}
    (lower : low ≤ value) (upper : value ≤ high) (width : high - low ≤ 2 * radius) :
    errorBand value radius ((low + high) / 2) := by
  simp only [errorBand]
  grind

theorem indistinguishable_lower {low high radius : R} (width : 2 * radius < high - low) :
    ∀ decision, ¬(errorBand low radius decision ∧ errorBand high radius decision) := by
  intro decision
  simp only [errorBand]
  grind

#print axioms shared_strip
#print axioms indistinguishable_iff
#print axioms midpoint_upper
#print axioms indistinguishable_lower

end SharpRecovery

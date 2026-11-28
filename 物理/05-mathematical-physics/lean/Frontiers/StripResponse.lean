import Frontiers.IsingStrip

set_option autoImplicit false

namespace Frontiers.StripResponse

open Frontiers.IsingStrip
open Column

def coefficient (previous : Column) (horizontal vertical : Nat) : Strip → Int
  | [] => if distance previous c0 = vertical ∧ horizontal = 0 then 1 else 0
  | col :: rest => sum8 fun chosen =>
      let h := horizontalDegree chosen
      let v := distance previous chosen
      if h ≤ horizontal ∧ v ≤ vertical then
        character col chosen * coefficient chosen (horizontal-h) (vertical-v) rest
      else 0

private theorem empty_selection (col : Column) : character col c0 = 1 := by cases col <;> decide

private theorem horizontal_zero (previous : Column) (v : Nat) (rest : Strip) :
    coefficient previous 0 v rest = if distance previous c0 = v then 1 else 0 := by
  induction rest generalizing previous v with
  | nil => simp [coefficient]
  | cons col rest ih =>
    simp [coefficient, sum8, horizontalDegree, empty_selection, ih, distance, bits]
    split <;> split <;> grind

def signSum (col : Column) : Int := character col c1 + character col c2 + character col c4

theorem fourth_coefficient (word : Strip) : coefficient c0 2 2 word = (word.map signSum).sum := by
  induction word with
  | nil => decide
  | cons col rest ih =>
    simp [coefficient, sum8, horizontalDegree, distance, bits, empty_selection, horizontal_zero, ih, signSum]
    omega

private def fromBits : Bool × Bool × Bool → Column
  | (false,false,false) => c0 | (true,false,false) => c1
  | (false,true,false) => c2 | (true,true,false) => c3
  | (false,false,true) => c4 | (true,false,true) => c5
  | (false,true,true) => c6 | (true,true,true) => c7

def toggle (col mask : Column) : Column := fromBits
  ((bits col).1 ^^ (bits mask).1, (bits col).2.1 ^^ (bits mask).2.1, (bits col).2.2 ^^ (bits mask).2.2)

def change (left right : Strip) (col mask : Column) :=
  coefficient c0 2 2 (left ++ col :: right) - coefficient c0 2 2 (left ++ toggle col mask :: right)

private theorem change_local (left right : Strip) (col mask : Column) :
    change left right col mask = signSum col - signSum (toggle col mask) := by
  induction left with
  | nil => simp [change, fourth_coefficient]; omega
  | cons head tail ih => simp [change, fourth_coefficient] at ih ⊢; omega

def readings (left right : Strip) (col : Column) : Int × Int × Int :=
  (change left right col c1, change left right col c3, change left right col c4)

theorem three_bond_readings (left right : Strip) (col : Column) :
    readings left right col = (2 * character col c1, 2 * (character col c1+character col c2), 2 * character col c4) := by
  simp only [readings, change_local]
  cases col <;> decide

def decode (data : Int × Int × Int) : Column :=
  fromBits (decide (data.1 < 0), decide (data.2.1 - data.1 < 0), decide (data.2.2 < 0))

def scan (left : Strip) : Strip → List (Int × Int × Int)
  | [] => []
  | col :: rest => readings left rest col :: scan (left ++ [col]) rest

theorem decode_scan (left word : Strip) : (scan left word).map decode = word := by
  induction word generalizing left with
  | nil => rfl
  | cons col rest ih =>
    simp only [scan, List.map_cons, ih, three_bond_readings]
    cases col <;> rfl

theorem labelled_response_reconstruction {left right : Strip} (same : scan [] left = scan [] right) :
    left = right := by
  rw [← decode_scan [] left, same, decode_scan]

open Lean.Grind

structure FaceTerm where
  horizontal : Nat
  vertical : Nat
  negative : Bool

private def prependFace (previous frustration chosen : Column) (term : FaceTerm) : FaceTerm :=
  ⟨horizontalDegree chosen + term.horizontal, distance previous chosen + term.vertical,
    negative frustration chosen ^^ term.negative⟩

def faceExpansion (previous : Column) : Strip → List FaceTerm
  | [] => [⟨0, distance previous c0, false⟩]
  | frustration :: rest => [c0,c1,c2,c3,c4,c5,c6,c7].flatMap fun chosen =>
      (faceExpansion chosen rest).map (prependFace previous frustration chosen)

variable {Scalar : Type} [CommRing Scalar]

private def signedValue (term : FaceTerm) (read : Nat → Nat → Scalar) : Scalar :=
  if term.negative then -(read term.horizontal term.vertical) else read term.horizontal term.vertical

private def readTerms (read : Nat → Nat → Scalar) : List FaceTerm → Scalar
  | [] => 0
  | term :: rest => signedValue term read + readTerms read rest

private def degreeIndicator (targetH targetV horizontal vertical : Nat) : Int :=
  if horizontal = targetH ∧ vertical = targetV then 1 else 0

def monomialCoefficient (horizontal vertical : Nat) (terms : List FaceTerm) : Int :=
  readTerms (degreeIndicator horizontal vertical) terms

def evaluateExpansion (horizontal vertical : Scalar) (terms : List FaceTerm) : Scalar :=
  readTerms (fun h v => horizontal^h * vertical^v) terms

private theorem read_append (read : Nat → Nat → Scalar) (left right : List FaceTerm) :
    readTerms read (left ++ right) = readTerms read left + readTerms read right := by
  induction left with
  | nil => simp [readTerms]; grind
  | cons term rest ih => simp only [List.cons_append, readTerms, ih]; grind

private theorem read_prepend (read : Nat → Nat → Scalar) (previous frustration chosen : Column)
    (terms : List FaceTerm) : readTerms read (terms.map (prependFace previous frustration chosen)) =
    (if negative frustration chosen then -(1:Scalar) else 1) * readTerms
      (fun h v => read (horizontalDegree chosen + h) (distance previous chosen + v)) terms := by
  induction terms with
  | nil => simp only [List.map_nil, readTerms]; grind
  | cons term rest ih =>
    simp only [List.map_cons, readTerms, ih]
    cases sign : negative frustration chosen <;> cases parity : term.negative <;>
      simp [prependFace, signedValue, sign, parity] <;> grind

private theorem read_face_step (read : Nat → Nat → Scalar) (previous frustration : Column) (rest : Strip) :
    readTerms read (faceExpansion previous (frustration :: rest)) = sum8 (fun chosen =>
    (if negative frustration chosen then -(1:Scalar) else 1) * readTerms
      (fun h v => read (horizontalDegree chosen + h) (distance previous chosen + v)) (faceExpansion chosen rest)) := by
  simp only [faceExpansion, List.flatMap_cons, List.flatMap_nil, List.append_nil, read_append, read_prepend, sum8]
  grind

private theorem read_zero (terms : List FaceTerm) : readTerms (fun _ _ => (0:Int)) terms = 0 := by
  induction terms with
  | nil => rfl
  | cons term rest ih => cases h : term.negative <;> simp [readTerms, signedValue, ih, h]

private theorem shifted_indicator (terms : List FaceTerm) (targetH targetV stepH stepV : Nat) :
    readTerms (fun h v => degreeIndicator targetH targetV (stepH+h) (stepV+v)) terms =
      if stepH ≤ targetH ∧ stepV ≤ targetV then monomialCoefficient (targetH-stepH) (targetV-stepV) terms else 0 := by
  split
  · unfold monomialCoefficient
    congr 1; funext h v
    unfold degreeIndicator
    split <;> split <;> omega
  · have none : (fun h v => degreeIndicator targetH targetV (stepH+h) (stepV+v)) = fun _ _ => (0:Int) := by
      funext h v
      unfold degreeIndicator
      split <;> omega
    rw [none, read_zero]

theorem face_expansion_coefficient (previous : Column) (horizontal vertical : Nat) (word : Strip) :
    monomialCoefficient horizontal vertical (faceExpansion previous word) = coefficient previous horizontal vertical word := by
  induction word generalizing previous horizontal vertical with
  | nil => simp [monomialCoefficient, faceExpansion, readTerms, signedValue, degreeIndicator, coefficient]; grind
  | cons frustration rest ih =>
    unfold monomialCoefficient
    rw [read_face_step, coefficient]
    congr 1; funext chosen
    rw [shifted_indicator]
    split <;> simp only [ih, character] <;> grind

private theorem read_scaled (read : Nat → Nat → Scalar) (factor : Scalar) (terms : List FaceTerm) :
    readTerms (fun h v => factor * read h v) terms = factor * readTerms read terms := by
  induction terms with
  | nil => simp only [readTerms]; grind
  | cons term rest ih =>
    simp only [readTerms, ih]
    cases sign : term.negative <;> simp [signedValue, sign] <;> grind

private theorem evaluate_step (horizontal vertical : Scalar) (previous frustration : Column) (rest : Strip) :
    evaluateExpansion horizontal vertical (faceExpansion previous (frustration :: rest)) = sum8 (fun chosen =>
      seam vertical previous chosen * mark horizontal frustration chosen *
      evaluateExpansion horizontal vertical (faceExpansion chosen rest)) := by
  unfold evaluateExpansion
  rw [read_face_step]
  congr 1; funext chosen
  have powers : (fun h v => horizontal^(horizontalDegree chosen + h) * vertical^(distance previous chosen + v)) =
      fun h v => (horizontal^horizontalDegree chosen * vertical^distance previous chosen) * (horizontal^h * vertical^v) := by
    funext h v
    rw [Semiring.pow_add, Semiring.pow_add]; grind
  rw [powers, read_scaled]
  cases sign : negative frustration chosen <;> simp [mark, seam, sign] <;> grind

private theorem sum_interchange (values : Column → Column → Scalar) :
    (sum8 fun first => sum8 fun second => values first second) = (sum8 fun second => sum8 fun first => values first second) := by
  dsimp [sum8]; grind

private theorem advance_from_faces (horizontal vertical : Scalar) (word : Strip) (field : Boundary Scalar) :
    advance horizontal vertical word (connect vertical field) c0 = sum8 (fun previous => field previous *
      evaluateExpansion horizontal vertical (faceExpansion previous word)) := by
  induction word generalizing field with
  | nil => simp [advance, connect, evaluateExpansion, faceExpansion, readTerms, signedValue, seam]; grind
  | cons frustration rest ih =>
    change advance horizontal vertical rest (connect vertical (applyMark horizontal frustration (connect vertical field))) c0 = _
    rw [ih]
    calc
      _ = sum8 (fun chosen => sum8 fun previous => field previous * (seam vertical previous chosen *
          mark horizontal frustration chosen * evaluateExpansion horizontal vertical (faceExpansion chosen rest))) := by
        congr 1; funext chosen
        dsimp [applyMark, connect, sum8]; grind
      _ = _ := by
        rw [sum_interchange]
        congr 1; funext previous
        rw [evaluate_step]; dsimp [sum8]; grind

theorem face_expansion_partition (horizontal vertical : Scalar) (word : Strip) :
    evaluateExpansion horizontal vertical (faceExpansion c0 word) = partition horizontal vertical word := by
  cases word with
  | nil => simp [partition, advance, outside, seam, evaluateExpansion, faceExpansion, readTerms, signedValue]; grind
  | cons frustration rest =>
    rw [evaluate_step]
    change _ = advance horizontal vertical rest (connect vertical (applyMark horizontal frustration (outside vertical))) c0
    rw [advance_from_faces]
    congr 1; funext chosen
    dsimp [applyMark, outside]; grind

end Frontiers.StripResponse

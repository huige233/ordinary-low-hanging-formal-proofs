import Std

namespace ProcessCover

open Std Lean.Grind

def rowCount (row : Nat → Bool) : Nat → Nat
  | 0 => 0
  | ticks + 1 => rowCount row ticks + (if row ticks then 1 else 0)

def copiesAt : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | row :: rows, tick => (if row tick then 1 else 0) + copiesAt rows tick

def totalAt (rows : List (Nat → Bool)) : Nat → Nat
  | 0 => 0
  | ticks + 1 => totalAt rows ticks + copiesAt rows ticks

theorem row_zero (row : Nat → Bool) (ticks : Nat)
    (absent : ∀ tick, tick < ticks → row tick = false) : rowCount row ticks = 0 := by
  induction ticks with
  | zero => rfl
  | succ ticks smaller =>
    simp only [rowCount, absent ticks (by omega)]
    simpa using smaller (fun tick before => absent tick (by omega))

theorem row_budget (row : Nat → Bool) (ticks : Nat)
    (apart : ∀ first last, first < last → last < ticks →
      row first = true → row last = true → False) : rowCount row ticks ≤ 1 := by
  induction ticks with
  | zero => simp [rowCount]
  | succ ticks smaller =>
    cases seen : row ticks with
    | false =>
      simp only [rowCount, seen, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact smaller (fun first last before inside => apart first last before (by omega))
    | true =>
      have empty : rowCount row ticks = 0 := row_zero row ticks (by
        intro tick before
        cases earlier : row tick with
        | false => rfl
        | true => exact False.elim (apart tick ticks before (by omega) earlier seen))
      simp [rowCount, seen, empty]

theorem add_row (row : Nat → Bool) (rest : List (Nat → Bool)) (ticks : Nat) :
    totalAt (row :: rest) ticks = rowCount row ticks + totalAt rest ticks := by
  induction ticks with
  | zero => rfl
  | succ ticks previous => simp only [totalAt, rowCount, copiesAt, previous]; omega

theorem packing_budget (rows : List (Nat → Bool)) (ticks : Nat)
    (apart : ∀ row ∈ rows, ∀ first last, first < last → last < ticks →
      row first = true → row last = true → False) : totalAt rows ticks ≤ rows.length := by
  induction rows with
  | nil =>
    induction ticks with
    | zero => simp [totalAt]
    | succ ticks smaller => simpa [totalAt, copiesAt] using smaller
  | cons row rest smaller =>
    have single := row_budget row ticks (apart row (by simp))
    have budget := smaller (fun other member => apart other (by simp [member]))
    simp only [add_row, List.length_cons]
    omega

theorem replication_demand (rows : List (Nat → Bool)) (ticks copies : Nat)
    (covered : ∀ tick, tick < ticks → copies ≤ copiesAt rows tick) :
    ticks * copies ≤ totalAt rows ticks := by
  induction ticks with
  | zero => simp [totalAt]
  | succ ticks smaller =>
    have prev := smaller (fun tick before => covered tick (by omega))
    have last := covered ticks (by omega)
    simp only [totalAt, Nat.succ_mul]; omega

theorem insufficient_aliquots (rows : List (Nat → Bool)) (ticks copies : Nat)
    (budget : rows.length < ticks * copies)
    (apart : ∀ row ∈ rows, ∀ first last, first < last → last < ticks →
      row first = true → row last = true → False) :
    ∃ tick, tick < ticks ∧ copiesAt rows tick < copies := by
  apply Classical.byContradiction
  intro missing
  have covered : ∀ tick, tick < ticks → copies ≤ copiesAt rows tick := by
    intro tick inside
    by_cases enough : copies ≤ copiesAt rows tick
    · exact enough
    · exact False.elim (missing ⟨tick, inside, by omega⟩)
  have supply := packing_budget rows ticks apart
  have demand := replication_demand rows ticks copies covered
  omega

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem narrow_interval_misses_pair {lo hi first last gap : R}
    (narrow : hi - lo < gap) (separated : first + gap ≤ last)
    (firstInside : lo ≤ first) (lastInside : last ≤ hi) : False := by grind

theorem strict_target_impossible (rows : List (Nat → Bool)) (ticks copies : Nat)
    (position : Nat → R) (gap : R)
    (budget : rows.length < ticks * copies)
    (separated : ∀ first last, first < last → last < ticks → position first + gap ≤ position last)
    (width : ∀ row ∈ rows, ∃ lo hi, hi - lo < gap ∧
      ∀ tick, tick < ticks → row tick = true → lo ≤ position tick ∧ position tick ≤ hi) :
    ∃ tick, tick < ticks ∧ copiesAt rows tick < copies := by
  apply insufficient_aliquots rows ticks copies budget
  intro row member first last before inside seesFirst seesLast
  obtain ⟨lo,hi,narrow,range⟩ := width row member
  exact narrow_interval_misses_pair narrow (separated first last before inside)
    (range first (by omega) seesFirst).1 (range last inside seesLast).2

theorem grid_covers (position : Nat → R) (value : R) (cells : Nat) (positive : 0 < cells)
    (low : position 0 ≤ value) (high : value ≤ position cells) :
    ∃ index, index < cells ∧ position index ≤ value ∧ value ≤ position (index + 1) := by
  induction cells with
  | zero => omega
  | succ cells smaller =>
    by_cases inside : position cells ≤ value
    · exact ⟨cells, by omega, inside, high⟩
    · have positivePrev : 0 < cells := by
        rcases cells with _ | prev
        · exact False.elim (inside low)
        · omega
      have below : value ≤ position cells := by grind
      obtain ⟨index,lt,left,right⟩ := smaller positivePrev below
      exact ⟨index, by omega, left, right⟩

def lossTwo (survival : R) : R := survival - survival * survival

theorem yield_superlevel {peakBoundary survival : R} (aboveHalf : 1 ≤ 2 * peakBoundary) :
    lossTwo peakBoundary ≤ lossTwo survival ↔
    1 - peakBoundary ≤ survival ∧ survival ≤ peakBoundary := by
  have factor : lossTwo survival - lossTwo peakBoundary =
      (survival - (1 - peakBoundary)) * (peakBoundary - survival) := by
    simp only [lossTwo]; grind
  constructor
  · intro level
    constructor
    · apply Classical.byContradiction
      intro low
      have firstNeg : survival - (1 - peakBoundary) < 0 := by grind
      have secondPos : 0 < peakBoundary - survival := by grind
      have neg := OrderedRing.mul_lt_mul_of_pos_right firstNeg secondPos
      grind
    · apply Classical.byContradiction
      intro high
      have firstPos : 0 < survival - (1 - peakBoundary) := by grind
      have secondNeg : peakBoundary - survival < 0 := by grind
      have neg := OrderedRing.mul_lt_mul_of_pos_left secondNeg firstPos
      grind
  · intro endpoints
    obtain ⟨lo, hi⟩ := endpoints
    have firstNonneg : 0 ≤ survival - (1 - peakBoundary) := by grind
    have secondNonneg : 0 ≤ peakBoundary - survival := by grind
    have product := OrderedRing.mul_nonneg firstNonneg secondNonneg
    grind

theorem cubic_endpoints {survival : R} (boundary : survival ^ 3 + survival = 1) :
    lossTwo (survival ^ 3) = lossTwo survival := by
  have identity : survival ^ 3 = 1 - survival := by grind
  rw [identity]
  simp only [lossTwo]
  grind

end ProcessCover

#print axioms ProcessCover.row_budget
#print axioms ProcessCover.packing_budget
#print axioms ProcessCover.replication_demand
#print axioms ProcessCover.insufficient_aliquots
#print axioms ProcessCover.narrow_interval_misses_pair
#print axioms ProcessCover.strict_target_impossible
#print axioms ProcessCover.grid_covers
#print axioms ProcessCover.yield_superlevel
#print axioms ProcessCover.cubic_endpoints

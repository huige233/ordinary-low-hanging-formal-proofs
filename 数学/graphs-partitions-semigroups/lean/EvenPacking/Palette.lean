import Lean

namespace GeneralPacking

def falseRank (mask : List Bool) (i : Nat) : Nat := (mask.take i).count false

def maskLabel (mask : List Bool) (i : Nat) : Nat :=
  if mask.getD i false then 0 else 1+falseRank mask i

private theorem falseRank_mono (mask : List Bool) {i j : Nat} (h : i ≤ j) :
    falseRank mask i ≤ falseRank mask j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    unfold falseRank
    rw [List.take_succ, List.count_append]
    omega

theorem falseRank_strict (mask : List Bool) (i j : Nat) (hi : i < mask.length)
    (hij : i < j) (bit : mask.getD i false = false) : falseRank mask i < falseRank mask j := by
  have value : mask[i] = false := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using bit
  have step : falseRank mask (i+1) = falseRank mask i + 1 := by
    unfold falseRank
    rw [List.take_succ, List.count_append, List.getElem?_eq_getElem hi, value]
    rfl
  have monotone := falseRank_mono mask (show i+1 ≤ j from hij)
  omega

private theorem count_bits (mask : List Bool) : mask.count false + mask.count true = mask.length := by
  induction mask with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp only [List.count_cons, List.length_cons] <;> simp <;> omega

theorem maskLabel_zero_iff (mask : List Bool) (i : Nat) :
    maskLabel mask i = 0 ↔ mask.getD i false = true := by
  unfold maskLabel
  cases mask.getD i false <;> simp <;> omega

theorem maskLabel_lt (mask : List Bool) (i : Nat) (hi : i < mask.length) :
    maskLabel mask i < 1+(mask.length-mask.count true) := by
  cases bit : mask.getD i false with
  | true => simp only [maskLabel, bit, if_true]; omega
  | false =>
    have bound := falseRank_strict mask i mask.length hi hi bit
    have at_end : falseRank mask mask.length = mask.count false := by
      simp only [falseRank, List.take_of_length_le (Nat.le_refl _)]
    have counts := count_bits mask
    simp only [maskLabel, bit, Bool.false_eq_true, if_false]
    omega

theorem maskLabel_injective (mask : List Bool) (i j : Nat)
    (hi : i < mask.length) (hj : j < mask.length) (nonzero : maskLabel mask i ≠ 0)
    (same : maskLabel mask i = maskLabel mask j) : i = j := by
  have false_of_nonzero (r : Nat) (nz : maskLabel mask r ≠ 0) : mask.getD r false = false := by
    cases bit : mask.getD r false with
    | false => rfl
    | true => exact False.elim (nz ((maskLabel_zero_iff mask r).mpr bit))
  have left := false_of_nonzero i nonzero
  have right := false_of_nonzero j (fun h => nonzero (same.trans h))
  simp only [maskLabel, left, right, Bool.false_eq_true, if_false] at same
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := falseRank_strict mask i j hi lt left
    omega
  · exact eq
  · have := falseRank_strict mask j i hj gt right
    omega

#print axioms maskLabel_lt
#print axioms maskLabel_injective

end GeneralPacking

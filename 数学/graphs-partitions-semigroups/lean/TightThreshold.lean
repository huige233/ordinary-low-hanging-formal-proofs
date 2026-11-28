import TruncatedSemigroup

namespace TruncatedSemigroup

def AperyTable (s : Family) : Prop :=
  ∀ level row col, Valid s row col → (Apery s (value s level row col) ↔ level = max row col)

def PFTable (s : Family) : Prop :=
  ∀ level row col, Valid s row col →
    (PseudoFrobenius s (value s level row col) ↔ level + 1 = max row col ∧ Frontier s row col)

private theorem first_row_corner (s : Family) : Valid s 0 (s.stride - 1) := by
  have := s.rows_min
  have := s.rows_fit
  exact ⟨by decide, by omega, by omega, Or.inl (by omega)⟩

private theorem last_row_corner (s : Family) : Valid s s.last (s.tail - 1) := by
  have := s.rows_min
  have := s.tail_pos
  have := s.tail_fit
  exact ⟨by omega, by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩

local macro "products" : tactic => `(tactic|
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_zero, Int.zero_mul, Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm,
    Int.mul_assoc] <;> omega))

theorem apery_corner_obstruction (s : Family) (short_column : s.dilation < s.stride - s.tail)
    (short_row : s.dilation < s.stride - s.last - 2) :
    Member s (value s (s.stride - 1) 0 (s.stride - 1) - base s) := by
  have := s.rows_min
  have := s.tail_pos
  apply (rectangle s _).mpr
  refine ⟨s.stride - 2 - s.dilation, s.last + 1, s.tail - 1,
    by omega, by omega, by omega, by omega, ?_⟩
  have offsets : (s.last + 1) * s.stride + (s.tail - 1) = base s + (s.stride - 1) := by
    unfold base
    rw [Int.add_mul, Int.one_mul]
    omega
  unfold value
  rw [offsets]
  simp only [Int.zero_mul, Int.zero_add, Int.sub_mul, Int.one_mul, Int.mul_add]
  omega

theorem aperyTable_necessary (s : Family) (table : AperyTable s) :
    aperyThreshold s ≤ s.dilation := by
  have := s.rows_min
  have := s.rows_fit
  have := s.dilation_pos
  unfold aperyThreshold
  apply Classical.byContradiction
  intro below
  have corner := (table (s.stride - 1) 0 (s.stride - 1) (first_row_corner s)).mpr (by omega)
  exact corner.2 (apery_corner_obstruction s (by omega) (by omega))

private theorem member_add_base_copies (s : Family) {number copies : Int} (member : Member s number)
    (nonnegative : 0 ≤ copies) : Member s (number + copies * base s) := by
  obtain ⟨plain, unit, jump, both, plainPos, unitPos, jumpPos, bothPos, equal⟩ := member
  refine ⟨plain + copies, unit, jump, both, by omega, unitPos, jumpPos, bothPos, ?_⟩
  rw [equal, Int.add_mul]
  omega

theorem pf_corner_obstruction (s : Family)
    (short_column : s.dilation < s.stride - s.tail) (short_row : s.dilation < s.stride - s.last - 1) :
    ¬(PseudoFrobenius s (value s (s.stride - 2) 0 (s.stride - 1)) ∧
      PseudoFrobenius s (value s (max s.last (s.tail - 1) - 1) s.last (s.tail - 1))) := by
  rintro ⟨first, last⟩
  have := s.rows_min
  have := s.rows_fit
  have := s.tail_pos
  let jump := value s 1 1 0
  have jumpMem : Member s jump :=
    (rectangle s _).mpr ⟨1, 1, 0, by decide, by decide, by decide, by decide, rfl⟩
  have jumpPos : 0 < jump := by
    have := Int.mul_pos (a := s.last) (b := s.stride) (by omega) (by omega)
    have := Int.mul_pos (a := s.dilation) (b := s.stride) s.dilation_pos (by omega)
    simp only [jump, value, base, Int.one_mul, Int.add_zero]
    omega
  let height := max s.last (s.tail - 1)
  let copies := s.stride - 2 - height - s.dilation
  have nonneg : 0 ≤ copies := by dsimp [copies, height]; omega
  have reaches := member_add_base_copies s (last.2 jump jumpPos jumpMem) nonneg
  have identity : value s (s.stride - 2) 0 (s.stride - 1) =
      (value s (max s.last (s.tail - 1) - 1) s.last (s.tail - 1) + jump) + copies * base s := by
    dsimp only [copies, height, jump, value, base]
    products
  apply first.1
  rw [identity]
  exact reaches

theorem pfTable_necessary (s : Family) (table : PFTable s) :
    frontierThreshold s ≤ s.dilation := by
  have := s.rows_min
  have := s.rows_fit
  unfold frontierThreshold
  apply Classical.byContradiction
  intro below
  have first := (table (s.stride - 2) 0 (s.stride - 1) (first_row_corner s)).mpr
    ⟨by omega, Or.inl ⟨by omega, rfl⟩⟩
  have last := (table (max s.last (s.tail - 1) - 1) s.last (s.tail - 1) (last_row_corner s)).mpr
    ⟨by omega, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  exact pf_corner_obstruction s (by omega) (by omega) ⟨first, last⟩

theorem apery_table_exact (s : Family) : AperyTable s ↔ aperyThreshold s ≤ s.dilation :=
  ⟨aperyTable_necessary s, fun bound _ _ _ good => apery_iff bound good⟩

theorem pf_table_exact (s : Family) : PFTable s ↔ frontierThreshold s ≤ s.dilation :=
  ⟨pfTable_necessary s, fun bound _ _ _ good => pseudoFrobenius_iff bound good⟩

end TruncatedSemigroup

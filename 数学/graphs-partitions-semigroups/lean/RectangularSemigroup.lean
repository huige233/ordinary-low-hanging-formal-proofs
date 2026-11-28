import Lean

namespace RectangularSemigroup

def value (rows stride level row col : Nat) : Nat :=
  (level * rows + row) * stride + col

inductive Member (rows stride : Nat) : Nat → Prop where
  | zero : Member rows stride 0
  | step {previous high low : Nat} (highBit : high ≤ 1) (lowBit : low ≤ 1)
      (prior : Member rows stride previous) :
      Member rows stride (previous + value rows stride 1 high low)

def PseudoFrobenius (rows stride gap : Nat) : Prop :=
  ¬Member rows stride gap ∧
    ∀ increment, 0 < increment → Member rows stride increment → Member rows stride (gap + increment)

private theorem value_add (rows stride level row col depth high low : Nat) :
    value rows stride level row col + value rows stride depth high low =
      value rows stride (level + depth) (row + high) (col + low) := by
  simp only [value, Nat.add_mul]
  omega

private theorem append_bit {rows stride level row col high low : Nat}
    (prior : Member rows stride (value rows stride level row col))
    (highBit : high ≤ 1) (lowBit : low ≤ 1) :
    Member rows stride (value rows stride (level + 1) (row + high) (col + low)) := by
  rw [← value_add]
  exact .step highBit lowBit prior

private theorem rectangle_mem {rows stride level row col : Nat}
    (rowBound : row ≤ level) (colBound : col ≤ level) :
    Member rows stride (value rows stride level row col) := by
  induction level generalizing row col with
  | zero =>
    have rowZero : row = 0 := by omega
    have colZero : col = 0 := by omega
    subst row; subst col
    simpa [value] using (Member.zero (rows := rows) (stride := stride))
  | succ level ih =>
    cases row with
    | zero =>
      cases col with
      | zero => exact append_bit (ih (Nat.zero_le _) (Nat.zero_le _)) (high := 0) (low := 0) (by decide) (by decide)
      | succ col => exact append_bit (ih (Nat.zero_le _) (show col ≤ level by omega)) (high := 0) (low := 1) (by decide) (by decide)
    | succ row =>
      cases col with
      | zero => exact append_bit (ih (show row ≤ level by omega) (Nat.zero_le _)) (high := 1) (low := 0) (by decide) (by decide)
      | succ col => exact append_bit (ih (show row ≤ level by omega) (show col ≤ level by omega)) (high := 1) (low := 1) (by decide) (by decide)

private theorem mem_representation {rows stride number : Nat} (member : Member rows stride number) :
    ∃ level row col, row ≤ level ∧ col ≤ level ∧ number = value rows stride level row col := by
  induction member with
  | zero => exact ⟨0, 0, 0, by decide, by decide, by simp [value]⟩
  | @step previous high low highBit lowBit _ ih =>
    obtain ⟨level, row, col, rowBound, colBound, rfl⟩ := ih
    exact ⟨level + 1, row + high, col + low, by omega, by omega, value_add ..⟩

private theorem leading_le {base left right rem : Nat} (small : rem < base)
    (bound : right * base ≤ left * base + rem) : right ≤ left := by
  apply Classical.byContradiction
  intro contrary
  have lower := Nat.mul_le_mul_right base (show left + 1 ≤ right by omega)
  simp only [Nat.add_mul, Nat.one_mul] at lower
  omega

private theorem digits_unique {base left right rem digit : Nat}
    (leftBound : rem < base) (rightBound : digit < base)
    (equal : left * base + rem = right * base + digit) : left = right ∧ rem = digit := by
  have one : right ≤ left := leading_le leftBound (by omega)
  have two : left ≤ right := leading_le rightBound (by omega)
  have same : left = right := by omega
  subst right
  exact ⟨rfl, by omega⟩

theorem membership_iff {rows stride level row col : Nat} (shape : rows ≤ stride)
    (rowSmall : row < rows) (colSmall : col < stride) :
    Member rows stride (value rows stride level row col) ↔ row ≤ level ∧ col ≤ level := by
  constructor
  · intro member
    by_cases large : stride ≤ level
    · omega
    obtain ⟨depth, high, low, highBound, lowBound, equal⟩ := mem_representation member
    unfold value at equal
    have topBound : depth * rows + high ≤ level * rows + row := leading_le colSmall (by omega)
    have depthBound : depth ≤ level := leading_le rowSmall (by omega)
    have digits := digits_unique colSmall (show low < stride by omega) equal
    have scaled := Nat.mul_le_mul_right rows depthBound
    omega
  · rintro ⟨one, two⟩
    exact rectangle_mem one two

private theorem mem_add {rows stride left right : Nat}
    (one : Member rows stride left) (two : Member rows stride right) : Member rows stride (left + right) := by
  induction two with
  | zero => simpa using one
  | step highBit lowBit _ ih => simpa [Nat.add_assoc] using Member.step highBit lowBit ih

private theorem generator_positive {rows stride : Nat} (rowPos : 0 < rows) (stridePos : 0 < stride)
    (high low : Nat) : 0 < value rows stride 1 high low := by
  simp only [value, Nat.one_mul]
  have product := Nat.mul_pos (show 0 < rows + high by omega) stridePos
  omega

private theorem gap_test {rows stride gap : Nat} (rowPos : 0 < rows) (stridePos : 0 < stride) :
    PseudoFrobenius rows stride gap ↔ ¬Member rows stride gap ∧
      ∀ high low, high ≤ 1 → low ≤ 1 → Member rows stride (gap + value rows stride 1 high low) := by
  constructor
  · rintro ⟨absent, every⟩
    refine ⟨absent, fun high low highBit lowBit => every _ (generator_positive rowPos stridePos ..) ?_⟩
    simpa using Member.step highBit lowBit (Member.zero (rows := rows) (stride := stride))
  · rintro ⟨absent, every⟩
    refine ⟨absent, ?_⟩
    intro increment positive generated
    cases generated with
    | zero => omega
    | @step previous high low highBit lowBit prior =>
      have added := mem_add (every high low highBit lowBit) prior
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using added

theorem coordinates (rows stride number : Nat) (rowPos : 0 < rows) (stridePos : 0 < stride) :
    ∃ level row col, row < rows ∧ col < stride ∧ number = value rows stride level row col := by
  let top := number / stride
  refine ⟨top / rows, top % rows, number % stride, Nat.mod_lt _ rowPos, Nat.mod_lt _ stridePos, ?_⟩
  have first := Nat.div_add_mod number stride
  have second := Nat.div_add_mod top rows
  rw [Nat.mul_comm rows (top / rows)] at second
  unfold value
  rw [second, Nat.mul_comm top stride]
  exact first.symm

private theorem above_conductor {rows stride number : Nat}
    (rowPos : 0 < rows) (stridePos : 0 < stride) (shape : rows ≤ stride)
    (large : (stride - 1) * (rows * stride) ≤ number) : Member rows stride number := by
  obtain ⟨level, row, col, rowSmall, colSmall, rfl⟩ := coordinates rows stride number rowPos stridePos
  have scale : (stride - 1) * rows * stride = (stride - 1) * (rows * stride) := Nat.mul_assoc ..
  unfold value at large
  have topBound : (stride - 1) * rows ≤ level * rows + row := leading_le colSmall (by omega)
  have levelBound : stride - 1 ≤ level := leading_le rowSmall topBound
  exact rectangle_mem (by omega) (by omega)

private theorem value_floor (rows stride level row col : Nat) :
    level * (rows * stride) ≤ value rows stride level row col := by
  unfold value
  rw [Nat.add_mul, ← Nat.mul_assoc]
  omega

private theorem carry_row (rows stride level col : Nat) :
    value rows stride level rows col = value rows stride (level + 1) 0 col := by
  simp [value, Nat.add_mul]

theorem pseudoFrobenius_iff {rows stride level row col : Nat} (rowMin : 2 ≤ rows)
    (shape : rows ≤ stride) (rowSmall : row < rows) (colSmall : col < stride) :
    PseudoFrobenius rows stride (value rows stride level row col) ↔
      level + 1 = max row col ∧ (col + 1 = stride ∨ (row + 1 = rows ∧ col < row)) := by
  have rowPos : 0 < rows := by omega
  have stridePos : 0 < stride := by omega
  rw [gap_test rowPos stridePos]
  constructor
  · rintro ⟨absent, every⟩
    have origin := every 0 0 (by decide) (by decide)
    rw [value_add, Nat.add_zero, Nat.add_zero] at origin
    have upper := (membership_iff shape rowSmall colSmall).mp origin
    have lower : ¬(row ≤ level ∧ col ≤ level) := fun bound => absent ((membership_iff shape rowSmall colSmall).mpr bound)
    have height : level + 1 = max row col := by omega
    refine ⟨height, ?_⟩
    by_cases endCol : col + 1 = stride
    · exact Or.inl endCol
    have nextCol : col + 1 < stride := by omega
    by_cases endRow : row + 1 = rows
    · have unit := every 0 1 (by decide) (by decide)
      rw [value_add, Nat.add_zero] at unit
      have bound := (membership_iff shape rowSmall nextCol).mp unit
      exact Or.inr ⟨endRow, by omega⟩
    · have diagonal := every 1 1 (by decide) (by decide)
      rw [value_add] at diagonal
      have bound := (membership_iff shape (show row + 1 < rows by omega) nextCol).mp diagonal
      omega
  · rintro ⟨height, edge⟩
    refine ⟨?_, ?_⟩
    · intro member
      have bound := (membership_iff shape rowSmall colSmall).mp member
      omega
    intro high low highBit lowBit
    rw [value_add]
    rcases edge with endCol | ⟨endRow, lesser⟩
    · have levelValue : level + 1 = stride - 1 := by omega
      apply above_conductor rowPos stridePos shape
      rw [← levelValue]
      exact value_floor ..
    · have levelValue : level + 1 = row := by omega
      by_cases excess : high = 0
      · subst high
        exact rectangle_mem (by omega) (by omega)
      · have carry : row + high = rows := by omega
        rw [carry, carry_row]
        exact rectangle_mem (by omega) (by omega)

def listedGap (rows stride index : Nat) : Nat :=
  if index < rows then value rows stride (stride - 2) index (stride - 1)
  else value rows stride (rows - 2) (rows - 1) (index - rows)

theorem enumeration_iff {rows stride number : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride) :
    PseudoFrobenius rows stride number ↔
      ∃ index : Fin (2 * rows - 1), listedGap rows stride index.val = number := by
  constructor
  · intro pseudo
    obtain ⟨level, row, col, rowSmall, colSmall, rfl⟩ := coordinates rows stride number (by omega) (by omega)
    obtain ⟨height, edge⟩ := (pseudoFrobenius_iff rowMin shape rowSmall colSmall).mp pseudo
    rcases edge with endCol | ⟨endRow, lesser⟩
    · refine ⟨⟨row, by omega⟩, ?_⟩
      change listedGap rows stride row = _
      simp only [listedGap, if_pos rowSmall]
      rw [show col = stride - 1 by omega, show level = stride - 2 by omega]
    · refine ⟨⟨rows + col, by omega⟩, ?_⟩
      change listedGap rows stride (rows + col) = _
      simp only [listedGap, if_neg (show ¬rows + col < rows by omega)]
      rw [show rows + col - rows = col by omega, show row = rows - 1 by omega, show level = rows - 2 by omega]
  · rintro ⟨⟨index, bound⟩, rfl⟩
    change PseudoFrobenius rows stride (listedGap rows stride index)
    by_cases first : index < rows
    · rw [listedGap, if_pos first, pseudoFrobenius_iff rowMin shape first (by omega)]
      omega
    · rw [listedGap, if_neg first, pseudoFrobenius_iff rowMin shape (by omega) (by omega)]
      omega

private theorem value_digits {rows stride level row col depth high low : Nat}
    (rowSmall : row < rows) (highSmall : high < rows) (colSmall : col < stride) (lowSmall : low < stride)
    (equal : value rows stride level row col = value rows stride depth high low) :
    row = high ∧ col = low := by
  have one := digits_unique colSmall lowSmall equal
  have two := digits_unique rowSmall highSmall one.1
  exact ⟨two.2, one.2⟩

theorem enumeration_injective {rows stride : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride)
    {left right : Fin (2 * rows - 1)} (equal : listedGap rows stride left.val = listedGap rows stride right.val) : left = right := by
  apply Fin.ext
  have one := left.isLt
  have two := right.isLt
  unfold listedGap at equal
  split at equal <;> split at equal
  all_goals
    have facts := value_digits (by omega) (by omega) (by omega) (by omega) equal
    omega

def IntMember (rows stride : Nat) (number : Int) : Prop :=
  ∃ natural : Nat, number = natural ∧ Member rows stride natural

def IntPseudoFrobenius (rows stride : Nat) (gap : Int) : Prop :=
  ¬IntMember rows stride gap ∧
    ∀ increment : Nat, 0 < increment → Member rows stride increment → IntMember rows stride (gap + increment)

private theorem cast_mem {rows stride natural : Nat} : IntMember rows stride (natural : Int) ↔ Member rows stride natural := by
  constructor
  · rintro ⟨other, equal, member⟩
    have identity : natural = other := by omega
    simpa [identity] using member
  · exact fun member => ⟨natural, rfl, member⟩

private theorem cast_pf {rows stride natural : Nat} :
    IntPseudoFrobenius rows stride (natural : Int) ↔ PseudoFrobenius rows stride natural := by
  constructor
  · rintro ⟨absent, shifted⟩
    refine ⟨fun member => absent (cast_mem.mpr member), ?_⟩
    intro increment positive member
    exact cast_mem.mp (shifted increment positive member)
  · rintro ⟨absent, shifted⟩
    refine ⟨fun member => absent (cast_mem.mp member), ?_⟩
    intro increment positive member
    exact cast_mem.mpr (shifted increment positive member)

private theorem small_member_zero {rows stride number : Nat} (member : Member rows stride number)
    (small : number < rows * stride) : number = 0 := by
  cases member with
  | zero => rfl
  | @step previous high low _ _ _ =>
    have floor := value_floor rows stride 1 high low
    simp only [Nat.one_mul] at floor
    omega

private theorem integer_pf_nonnegative {rows stride : Nat} {gap : Int} (rowMin : 2 ≤ rows) (shape : rows ≤ stride)
    (pseudo : IntPseudoFrobenius rows stride gap) : 0 ≤ gap := by
  apply Classical.byContradiction
  intro negative
  let base := rows * stride
  have lower := Nat.mul_le_mul_right stride rowMin
  have baseLarge : 1 < base := by dsimp [base]; omega
  have baseMem : Member rows stride base := by
    simpa [value, base] using Member.step (high := 0) (low := 0) (by decide) (by decide) (Member.zero (rows := rows) (stride := stride))
  have nextMem : Member rows stride (base + 1) := by
    simpa [value, base] using Member.step (high := 0) (low := 1) (by decide) (by decide) (Member.zero (rows := rows) (stride := stride))
  obtain ⟨first, firstEq, firstMem⟩ := pseudo.2 base (by omega) baseMem
  have firstSmall : first < base := by omega
  have firstZero := small_member_zero firstMem firstSmall
  obtain ⟨second, secondEq, secondMem⟩ := pseudo.2 (base + 1) (by omega) nextMem
  have secondSmall : second < base := by omega
  have secondZero := small_member_zero secondMem secondSmall
  omega

theorem integer_type_exact {rows stride : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride) (number : Int) :
    IntPseudoFrobenius rows stride number ↔
      ∃ index : Fin (2 * rows - 1), (listedGap rows stride index.val : Int) = number ∧
        ∀ other : Fin (2 * rows - 1), (listedGap rows stride other.val : Int) = number → other = index := by
  constructor
  · intro member
    have nonneg := integer_pf_nonnegative rowMin shape member
    cases number with
    | negSucc index => exact False.elim ((Int.negSucc_not_nonneg index).mp nonneg)
    | ofNat natural =>
      obtain ⟨index, equal⟩ := (enumeration_iff rowMin shape).mp (cast_pf.mp member)
      refine ⟨index, Int.ofNat_inj.mpr equal, ?_⟩
      intro other otherEqual
      apply enumeration_injective rowMin shape
      exact (Int.ofNat_inj.mp otherEqual).trans equal.symm
  · rintro ⟨index, rfl, _⟩
    exact cast_pf.mpr ((enumeration_iff rowMin shape).mpr ⟨index, rfl⟩)

theorem all_indices_are_pseudo {rows stride : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride)
    (index : Fin (2 * rows - 1)) : IntPseudoFrobenius rows stride (listedGap rows stride index.val : Int) :=
  cast_pf.mpr ((enumeration_iff rowMin shape).mpr ⟨index, rfl⟩)

theorem frobenius_exact {rows stride : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride) :
    let conductor := (stride - 1) * (rows * stride)
    ¬Member rows stride (conductor - 1) ∧ ∀ number ≥ conductor, Member rows stride number := by
  dsimp only
  have rowFix : rows - 1 + 1 = rows := by omega
  have heightFix : stride - 2 + 1 = stride - 1 := by omega
  have before : value rows stride (stride - 2) (rows - 1) (stride - 1) + 1 = (stride - 1) * (rows * stride) := by
    calc
      _ = ((stride - 2) * rows + (rows - 1)) * stride + stride := by unfold value; omega
      _ = (((stride - 2) * rows + (rows - 1)) + 1) * stride := by simp [Nat.add_mul]
      _ = ((stride - 1) * rows) * stride := by
        apply congrArg (fun top : Nat => top * stride)
        rw [Nat.add_assoc, rowFix, ← heightFix]
        exact (Nat.succ_mul (stride - 2) rows).symm
      _ = _ := Nat.mul_assoc ..
  refine ⟨?_, fun _ large => above_conductor (by omega) (by omega) shape large⟩
  rw [show (stride - 1) * (rows * stride) - 1 = value rows stride (stride - 2) (rows - 1) (stride - 1) by omega]
  intro member
  have bound := (membership_iff shape (show rows - 1 < rows by omega) (show stride - 1 < stride by omega)).mp member
  omega

def Atom (rows stride number : Nat) : Prop :=
  0 < number ∧ Member rows stride number ∧
    ∀ left right, Member rows stride left → Member rows stride right → left + right = number → left = 0 ∨ right = 0

theorem atom_iff_generator {rows stride number : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride) :
    Atom rows stride number ↔
      ∃ high low, high ≤ 1 ∧ low ≤ 1 ∧ number = value rows stride 1 high low := by
  constructor
  · rintro ⟨positive, member, indecomposable⟩
    cases member with
    | zero => omega
    | @step previous high low highBit lowBit prior =>
      have genMem : Member rows stride (value rows stride 1 high low) := by
        simpa using Member.step highBit lowBit (Member.zero (rows := rows) (stride := stride))
      have disjoint := indecomposable _ _ prior genMem rfl
      have positiveGen := generator_positive (rows := rows) (stride := stride) (by omega) (by omega) high low
      exact ⟨high, low, highBit, lowBit, by omega⟩
  · rintro ⟨high, low, highBit, lowBit, rfl⟩
    refine ⟨generator_positive (by omega) (by omega) high low, ?_, ?_⟩
    · simpa using Member.step highBit lowBit (Member.zero (rows := rows) (stride := stride))
    intro left right leftMem rightMem sum
    by_cases small : left < rows * stride
    · exact Or.inl (small_member_zero leftMem small)
    apply Or.inr (small_member_zero rightMem ?_)
    have highBound := Nat.mul_le_mul_right stride highBit
    have baseBound := Nat.mul_le_mul_right stride rowMin
    simp only [Nat.one_mul] at highBound
    simp only [value, Nat.one_mul, Nat.add_mul] at sum
    omega

theorem generator_digits {rows stride high low otherHigh otherLow : Nat} (rowMin : 2 ≤ rows) (shape : rows ≤ stride)
    (highBit : high ≤ 1) (lowBit : low ≤ 1) (otherHighBit : otherHigh ≤ 1) (otherLowBit : otherLow ≤ 1) :
    value rows stride 1 high low = value rows stride 1 otherHigh otherLow ↔ high = otherHigh ∧ low = otherLow := by
  constructor
  · exact value_digits (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨rfl, rfl⟩
    rfl

end RectangularSemigroup

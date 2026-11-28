import Lean

namespace GeneralPacking

private def lowBlock : Nat → List Bool
  | 0 => [false]
  | width + 1 => true :: false :: lowBlock width

private def blockWord : List Nat → List Bool
  | [] => []
  | width :: widths => lowBlock width ++ blockWord widths

def blockPattern (p A B : Nat) : List Bool :=
  blockWord (List.replicate A p ++ List.replicate B (p-1))

private theorem lowBlock_length (width : Nat) :
    (lowBlock width).length = 2*width+1 := by
  induction width with
  | zero => rfl
  | succ width ih => simp only [lowBlock, List.length_cons, ih]; omega

private theorem lowBlock_count (width : Nat) : (lowBlock width).count true = width := by
  induction width with
  | zero => decide
  | succ width ih => simp [lowBlock, List.count_cons, ih]

private theorem blockWord_append (first second : List Nat) :
    blockWord (first ++ second) = blockWord first ++ blockWord second := by
  induction first with
  | nil => rfl
  | cons width widths ih =>
    change lowBlock width ++ blockWord (widths ++ second) =
      (lowBlock width ++ blockWord widths) ++ blockWord second
    rw [ih, List.append_assoc]

private theorem blockWord_replicate_length (n width : Nat) :
    (blockWord (List.replicate n width)).length = n*(2*width+1) := by
  induction n with
  | zero => simp [blockWord]
  | succ n ih =>
    simp only [List.replicate_succ, blockWord, List.length_append, lowBlock_length, ih,
      Nat.succ_mul]
    omega

private theorem blockWord_replicate_count (n width : Nat) :
    (blockWord (List.replicate n width)).count true = width*n := by
  induction n with
  | zero => simp [blockWord]
  | succ n ih =>
    simp only [List.replicate_succ, blockWord, List.count_append, lowBlock_count, ih,
      Nat.mul_succ]
    omega

theorem blockPattern_length (p A B : Nat) (hp : 1 ≤ p) :
    (blockPattern p A B).length = A*(2*p+1) + B*(2*p-1) := by
  have shortWidth : 2*(p-1)+1 = 2*p-1 := by omega
  simp only [blockPattern, blockWord_append, List.length_append, blockWord_replicate_length,
    shortWidth]

theorem blockPattern_count (p A B : Nat) :
    (blockPattern p A B).count true = p*A+(p-1)*B := by
  simp only [blockPattern, blockWord_append, List.count_append, blockWord_replicate_count]

private theorem readLeft {first second : List Bool} {i : Nat} (h : i < first.length) :
    (first ++ second).getD i false = first.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append h]

private theorem readRight {first second : List Bool} {i : Nat} (h : first.length ≤ i) :
    (first ++ second).getD i false = second.getD (i-first.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem lowBlock_index (width i : Nat) (h : (lowBlock width).getD i false = true) :
    i % 2 = 0 ∧ i+3 ≤ 2*width+1 := by
  induction width generalizing i with
  | zero => cases i <;> simp [lowBlock] at h
  | succ width ih =>
    cases i with
    | zero => constructor <;> omega
    | succ i =>
      cases i with
      | zero => contradiction
      | succ i =>
        change (lowBlock width).getD i false = true at h
        have facts := ih i h
        omega

private def admissible (p : Nat) (widths : List Nat) : Prop :=
  ∀ width ∈ widths, width = p ∨ width+1 = p

private theorem firstEven {p i : Nat} {widths : List Nat} (good : admissible p widths)
    (bound : i < 2*p-1) (marked : (blockWord widths).getD i false = true) : i % 2 = 0 := by
  cases widths with
  | nil => contradiction
  | cons width widths =>
    have head := good width (by simp)
    have inside : i < (lowBlock width).length := by rw [lowBlock_length]; omega
    rw [blockWord, readLeft inside] at marked
    exact (lowBlock_index width i marked).1

private theorem markedWord_length {p i : Nat} {widths : List Nat} (good : admissible p widths)
    (marked : (blockWord widths).getD i false = true) : 2*p-1 ≤ (blockWord widths).length := by
  cases widths with
  | nil => contradiction
  | cons width widths =>
    have head := good width (by simp)
    simp only [blockWord, List.length_append, lowBlock_length]
    omega

private theorem finiteWord_independent {p : Nat} (widths : List Nat) (good : admissible p widths)
    (i j : Nat) (ordered : i < j) (markedI : (blockWord widths).getD i false = true)
    (markedJ : (blockWord widths).getD j false = true) : j-i ≠ 1 ∧ j-i ≠ 2*p := by
  induction widths generalizing i j with
  | nil => contradiction
  | cons width widths ih =>
    have head := good width (by simp)
    have tail : admissible p widths := fun value member => good value (List.Mem.tail _ member)
    have lengthEq := lowBlock_length width
    rw [blockWord] at markedI markedJ
    by_cases insideI : i < (lowBlock width).length
    · rw [readLeft insideI] at markedI
      have lowI := lowBlock_index width i markedI
      by_cases insideJ : j < (lowBlock width).length
      · rw [readLeft insideJ] at markedJ
        have lowJ := lowBlock_index width j markedJ
        omega
      · rw [readRight (Nat.le_of_not_gt insideJ)] at markedJ
        constructor
        · omega
        · intro edge
          have evenJ := firstEven tail (i := j-(lowBlock width).length) (by omega) markedJ
          omega
    · rw [readRight (Nat.le_of_not_gt insideI)] at markedI
      rw [readRight (by omega : (lowBlock width).length ≤ j)] at markedJ
      have separated := ih tail (i-(lowBlock width).length) (j-(lowBlock width).length)
        (by omega) markedI markedJ
      omega

private theorem readThree (tile : List Bool) (index : Nat) (bound : index < 3*tile.length) :
    (tile ++ (tile ++ tile)).getD index false = tile.getD (index%tile.length) false := by
  by_cases first : index < tile.length
  · rw [readLeft first, Nat.mod_eq_of_lt first]
  · have next := Nat.le_of_not_gt first
    rw [readRight next, Nat.mod_eq_sub_mod next]
    by_cases second : index-tile.length < tile.length
    · rw [readLeft second, Nat.mod_eq_of_lt second]
    · have last := Nat.le_of_not_gt second
      rw [readRight last, Nat.mod_eq_sub_mod last, Nat.mod_eq_of_lt (by omega)]

private theorem periodicWord_independent {p : Nat} (hp : 1 ≤ p) (widths : List Nat)
    (good : admissible p widths) (i j : Int) (ordered : i < j)
    (markedI : (blockWord widths).getD ((i % ((blockWord widths).length : Int)).toNat) false = true)
    (markedJ : (blockWord widths).getD ((j % ((blockWord widths).length : Int)).toNat) false = true) :
    j-i ≠ 1 ∧ j-i ≠ 2*(p : Int) := by
  let tile := blockWord widths
  let period := tile.length
  let start := (i % (period : Int)).toNat
  let gap := (j-i).toNat
  change tile.getD start false = true at markedI
  change tile.getD ((j % (period : Int)).toNat) false = true at markedJ
  have size : 2*p-1 ≤ period := markedWord_length good markedI
  have pos : 0 < (period : Int) := by omega
  have nonnegI := Int.emod_nonneg i (by omega : (period : Int) ≠ 0)
  have boundedI := Int.emod_lt_of_pos i pos
  have startEq : (start : Int) = i % (period : Int) := Int.toNat_of_nonneg nonnegI
  have gapEq : (gap : Int) = j-i := Int.toNat_of_nonneg (by omega)
  have lt : start < period := by omega
  have indexEq : (start+gap)%period = (j % (period : Int)).toNat := by
    have castEq : (((start+gap)%period : Nat) : Int) = j % (period : Int) := by
      rw [Int.ofNat_emod, Int.natCast_add, startEq, gapEq, Int.emod_add_emod]
      congr 1 <;> omega
    exact congrArg Int.toNat castEq
  have repeated : admissible p (widths ++ (widths ++ widths)) := by
    intro width member
    simp only [List.mem_append] at member
    rcases member with member | member | member <;> exact good width member
  have localCheck (small : gap ≤ 2*p) : gap ≠ 1 ∧ gap ≠ 2*p := by
    have lhs : (tile ++ (tile ++ tile)).getD start false = true := by
      rw [readThree _ _ (by change start < 3*period; omega), Nat.mod_eq_of_lt lt]
      exact markedI
    have rhs : (tile ++ (tile ++ tile)).getD (start+gap) false = true := by
      rw [readThree _ _ (by change start+gap < 3*period; omega)]
      change tile.getD ((start+gap)%period) false = true
      rw [indexEq]
      exact markedJ
    have independent := finiteWord_independent (widths ++ (widths ++ widths)) repeated
      start (start+gap) (by omega)
    rw [blockWord_append, blockWord_append] at independent
    have result := independent lhs rhs
    omega
  constructor <;> intro edge <;> have separated := localCheck (by omega) <;> omega

theorem blockPattern_independent (p A B : Nat) (hp : 1 ≤ p) (i j : Int) (hij : i < j)
    (hi : (blockPattern p A B).getD ((i % ((blockPattern p A B).length : Int)).toNat) false = true)
    (hj : (blockPattern p A B).getD ((j % ((blockPattern p A B).length : Int)).toNat) false = true) :
    j-i ≠ 1 ∧ j-i ≠ 2*(p : Int) := by
  apply periodicWord_independent hp _ _ i j hij hi hj
  intro width member
  simp only [List.mem_append, List.mem_replicate] at member
  omega

end GeneralPacking

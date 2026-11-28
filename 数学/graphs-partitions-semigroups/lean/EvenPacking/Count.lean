import Lean

namespace GeneralPacking

private def total (weight : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total weight n + weight n

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a + b) = total f a + total (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    change total f (a+b) + f (a+b) = total f a + (total (fun i => f (a+i)) b + f (a+b))
    rw [ih, Nat.add_assoc]

private theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [total, Nat.add_zero] using ih

private theorem total_indicator (value n : Nat) :
    total (fun j => if value = j then 1 else 0) n = if value < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih]
    split <;> split <;> split <;> omega

def occurrences (c : Nat → Nat) (j start len : Nat) : Nat :=
  total (fun i => if c (start + i) = j then 1 else 0) len

private theorem occurrences_succ (c : Nat → Nat) (j start len : Nat) :
    occurrences c j start (len+1) = occurrences c j start len +
      (if c (start+len) = j then 1 else 0) := rfl

private theorem occurrences_split (c : Nat → Nat) (j start a b : Nat) :
    occurrences c j start (a+b) = occurrences c j start a + occurrences c j (start+a) b := by
  unfold occurrences
  rw [total_split]
  simp only [Nat.add_assoc]

private theorem occurrences_total (c : Nat → Nat) (colors len : Nat)
    (palette : ∀ i, c i < colors) : total (fun j => occurrences c j 0 len) colors = len := by
  induction len with
  | zero => exact total_zero colors
  | succ len ih =>
    simp only [occurrences_succ, Nat.zero_add, total_add, total_indicator, if_pos (palette len), ih]

private theorem block_bound (c : Nat → Nat) (j width bound : Nat)
    (block : ∀ start, occurrences c j start width ≤ bound) (n start : Nat) :
    occurrences c j start (n*width) ≤ n*bound := by
  induction n with
  | zero => simp [occurrences, total]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, occurrences_split]
    exact Nat.add_le_add ih (block _)

private theorem occurrences_zero (c : Nat → Nat) (j start len : Nat)
    (h : ∀ i, i < len → c (start+i) ≠ j) : occurrences c j start len = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [occurrences_succ, ih (fun i hi => h i (by omega)), if_neg (h len (by omega))]

private theorem at_most_one (c : Nat → Nat) (j start len : Nat)
    (h : ∀ a b, a < b → b < len → c (start+a) = j → c (start+b) ≠ j) :
    occurrences c j start len ≤ 1 := by
  induction len with
  | zero => exact Nat.zero_le _
  | succ len ih =>
    rw [occurrences_succ]
    by_cases last : c (start+len) = j
    · rw [if_pos last,
        occurrences_zero c j start len (fun i hi eq => h i len hi (by omega) eq last)]
      decide
    · rw [if_neg last, Nat.add_zero]
      exact ih (fun a b hab hb => h a b hab (by omega))

theorem odd_cycle_block (p : Nat) (hp : 0 < p) (c : Nat → Nat)
    (low : ∀ a b, a < b → c a = 0 → c b = 0 → b-a ≠ 1 ∧ b-a ≠ 2*p)
    (start : Nat) : occurrences c 0 start (2*p+1) ≤ p := by
  have pair (offset : Nat) : occurrences c 0 offset 2 ≤ 1 := by
    apply at_most_one
    intro a b hab hb ha heq
    have edge := (low (offset+a) (offset+b) (by omega) ha heq).1
    omega
  have even (offset : Nat) : occurrences c 0 offset (2*p) ≤ p := by
    simpa only [Nat.mul_comm p 2, Nat.mul_one] using block_bound c 0 2 1 pair p offset
  by_cases first : c start = 0
  · have last : c (start+2*p) ≠ 0 := by
      intro eq
      have edge := (low start (start+2*p) (by omega) first eq).2
      omega
    rw [occurrences_succ, if_neg last, Nat.add_zero]
    exact even start
  · have one : occurrences c 0 start 1 = 0 := by simp [occurrences, total, first]
    rw [Nat.add_comm (2*p) 1, occurrences_split, one, Nat.zero_add]
    exact even (start+1)

private theorem palette_sum (weight : Nat → Nat) (other special limit : Nat)
    (low : weight 0 ≤ special) (high : ∀ j, 0 < j → weight j ≤ limit) :
    total weight (other+1) ≤ special + limit*other := by
  induction other with
  | zero => simpa [total] using low
  | succ other ih =>
    have hh := high (other+1) (by omega)
    change total weight (other+1) + weight (other+1) ≤ special + limit*(other+1)
    rw [Nat.mul_succ]
    omega

theorem palette_lower (p width colors : Nat) (hp : 0 < p) (c : Nat → Nat)
    (palette : ∀ i, c i < colors)
    (low : ∀ a b, a < b → c a = 0 → c b = 0 → b-a ≠ 1 ∧ b-a ≠ 2*p)
    (high : ∀ a b, a < b → c a ≠ 0 → c a = c b → width ≤ b-a) :
    (p+1)*width ≤ (2*p+1)*(colors-1) := by
  let g := 2*p+1
  have lo : occurrences c 0 0 (g*width) ≤ p*width := by
    simpa only [Nat.mul_comm width] using block_bound c 0 g p (odd_cycle_block p hp c low) width 0
  have hi (j : Nat) (hj : 0 < j) : occurrences c j 0 (g*width) ≤ g := by
    have block (start : Nat) : occurrences c j start width ≤ 1 := by
      apply at_most_one
      intro a b hab hb ha heq
      have sep := high (start+a) (start+b) (by omega) (by omega) (ha.trans heq.symm)
      omega
    simpa only [Nat.mul_one] using block_bound c j width 1 block g 0
  cases colors with
  | zero => exact False.elim (Nat.not_lt_zero _ (palette 0))
  | succ other =>
    have bound := palette_sum (fun j => occurrences c j 0 (g*width)) other (p*width) g lo hi
    rw [occurrences_total _ _ _ palette] at bound
    change (p+1)*width ≤ g*other
    have split : g*width = p*width+(p+1)*width := by
      rw [← Nat.add_mul]
      apply congrArg (· * width)
      dsimp [g]
      omega
    rw [split] at bound
    exact Nat.le_of_add_le_add_left bound

#print axioms odd_cycle_block
#print axioms palette_lower

end GeneralPacking

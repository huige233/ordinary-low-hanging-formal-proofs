import Reversal4

namespace Reversal4

def thueMorse (n : Nat) : Nat :=
  if n = 0 then 0 else
    if n % 2 = 0 then thueMorse (n / 2) else 1 - thueMorse (n / 2)
termination_by n
decreasing_by all_goals (change n / 2 < n; omega)

theorem thueMorse_binary (n : Nat) : thueMorse n ≤ 1 := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    rw [thueMorse]
    split
    · decide
    · rename_i hn
      split
      · exact ih (n / 2) (by omega)
      · omega

theorem thueMorse_even (n : Nat) : thueMorse (2 * n) = thueMorse n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · rw [thueMorse]
    simp only [show 2 * n ≠ 0 by omega, if_false, show (2 * n) % 2 = 0 by omega, if_true,
      show 2 * n / 2 = n by omega]

theorem thueMorse_odd (n : Nat) : thueMorse (2 * n + 1) = 1 - thueMorse n := by
  rw [thueMorse]
  simp only [show 2 * n + 1 ≠ 0 by omega, if_false,
    show (2 * n + 1) % 2 ≠ 0 by omega, show (2 * n + 1) / 2 = n by omega]

private theorem even_entry (n : Nat) (hn : n % 2 = 0) : thueMorse n = thueMorse (n / 2) := by
  exact (congrArg thueMorse (show n = 2 * (n / 2) by omega)).trans (thueMorse_even _)

private theorem odd_entry (n : Nat) (hn : n % 2 ≠ 0) : thueMorse n = 1 - thueMorse (n / 2) := by
  exact (congrArg thueMorse (show n = 2 * (n / 2) + 1 by omega)).trans (thueMorse_odd _)

private theorem contract_equal (a b : Nat) (parity : a % 2 = b % 2) (eq : thueMorse a = thueMorse b) :
    thueMorse (a / 2) = thueMorse (b / 2) := by
  by_cases ha : a % 2 = 0
  · rw [even_entry a ha, even_entry b (by omega)] at eq
    exact eq
  · rw [odd_entry a ha, odd_entry b (by omega)] at eq
    have ba := thueMorse_binary (a / 2)
    have bb := thueMorse_binary (b / 2)
    omega

private theorem double_starts_odd (n : Nat) (eq : thueMorse n = thueMorse (n + 1)) : n % 2 = 1 := by
  by_cases hn : n % 2 = 0
  · have first := even_entry n hn
    have second := odd_entry (n + 1) (by omega)
    rw [show (n + 1) / 2 = n / 2 by omega] at second
    have bound := thueMorse_binary (n / 2)
    omega
  · omega

private theorem odd_overlap_impossible (start p : Nat) (hodd : p % 2 = 1)
    (hit : Matches thueMorse start p (p + 1)) : False := by
  have noDouble (j : Nat) (hj : j < p) : thueMorse (start + j) ≠ thueMorse (start + (j + 1)) := by
    intro eq
    have first := double_starts_odd (start + j) eq
    have v0 := hit j (by omega)
    have v1 := hit (j + 1) (by omega)
    have pair : thueMorse (start + p + j) = thueMorse (start + p + j + 1) := v0.symm.trans (eq.trans v1)
    have next := double_starts_odd (start + p + j) pair
    omega
  have alternate (j : Nat) : j ≤ p → thueMorse (start + j) =
      (if j % 2 = 0 then thueMorse start else 1 - thueMorse start) := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have ne := noDouble j (by omega)
      have prevBound := thueMorse_binary (start + j)
      have nextBound := thueMorse_binary (start + (j + 1))
      have startBound := thueMorse_binary start
      by_cases hpar : j % 2 = 0
      · rw [if_pos hpar] at prev
        rw [if_neg (show (j + 1) % 2 ≠ 0 by omega)]
        omega
      · rw [if_neg hpar] at prev
        rw [if_pos (show (j + 1) % 2 = 0 by omega)]
        omega
  have alt := alternate p (by omega)
  rw [if_neg (show p % 2 ≠ 0 by omega)] at alt
  have endpoints : thueMorse start = thueMorse (start + p) := hit 0 (by omega)
  have startBound := thueMorse_binary start
  omega

theorem thueMorse_overlap_free (start p : Nat) (hp : 0 < p) :
    ¬ Matches thueMorse start p (p + 1) := by
  induction p using Nat.strongInductionOn generalizing start with
  | ind p ih =>
    intro hit
    by_cases heven : p % 2 = 0
    · let q := p / 2
      apply ih q (by dsimp [q]; omega) (start / 2) (by dsimp [q]; omega)
      intro j hj
      have equalPair := hit (2 * j) (by dsimp [q] at hj; omega)
      have parent := contract_equal (start + 2 * j) (start + p + 2 * j) (by omega) equalPair
      simpa only [show (start + 2 * j) / 2 = start / 2 + j by omega,
        show (start + p + 2 * j) / 2 = start / 2 + q + j by dsimp [q]; omega] using parent
    · exact odd_overlap_impossible start p (by omega) hit

def ternaryDifference (n : Nat) : Fin 3 :=
  ⟨1 + thueMorse (n + 1) - thueMorse n, by
    have bound := thueMorse_binary (n + 1)
    omega⟩

theorem ternaryDifference_square_free : SquareFree ternaryDifference := by
  intro start p hp hit
  have conserved (j : Nat) : j ≤ p →
      thueMorse (start + p + j) + thueMorse start = thueMorse (start + j) + thueMorse (start + p) := by
    induction j with
    | zero => intro _; simp [Nat.add_comm]
    | succ j ih =>
      intro hj
      have old := ih (by omega)
      have next := congrArg Fin.val (hit j (by omega))
      dsimp [ternaryDifference] at next
      have firstBound := thueMorse_binary (start + j)
      have shiftedBound := thueMorse_binary (start + p + j)
      change thueMorse (start + p + j + 1) + thueMorse start =
        thueMorse (start + j + 1) + thueMorse (start + p)
      omega
  have ends := conserved p (by omega)
  have firstBound := thueMorse_binary start
  have lastBound := thueMorse_binary (start + p + p)
  have middle : thueMorse (start + p) = thueMorse start := by omega
  apply thueMorse_overlap_free start p hp
  intro j hj
  have equality := conserved j (by omega)
  omega

theorem ternaryDifference_eleven_sixths :
    Matches ternaryDifference 22 6 5 ∧ 7 * 6 < 4 * (6 + 5) := by
  constructor
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with h | h | h | h | h <;> subst j <;> apply Fin.ext <;> simp [ternaryDifference, thueMorse]
  · decide

def infiniteAvoider : Nat → Fin 5 := ochemImage ternaryDifference

theorem infiniteAvoider_avoids : ¬ OccursPsi4 infiniteAvoider :=
  ochem_avoids ternaryDifference ternaryDifference_square_free

theorem five_avoidable : ∃ w : Nat → Fin 5, ¬ OccursPsi4 w :=
  ⟨infiniteAvoider, infiniteAvoider_avoids⟩

end Reversal4

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine

abbrev Spine := ℕ × ℕ × ℕ × ℕ
abbrev Poly := Polynomial ℚ

def palette : Finset ℕ := {0, 1, 2, 3}

def spines : Finset Spine :=
  (palette ×ˢ palette ×ˢ palette ×ˢ palette).filter fun colors =>
    colors.1 ≠ colors.2.1 ∧ colors.2.1 ≠ colors.2.2.1 ∧ colors.2.2.1 ≠ colors.2.2.2

def weight (colors : Spine) : ℕ := colors.1 + colors.2.1 + colors.2.2.1 + colors.2.2.2

def positive (colors : Spine) : Prop :=
  0 < colors.1 ∧ 0 < colors.2.1 ∧ 0 < colors.2.2.1 ∧ 0 < colors.2.2.2

instance (colors : Spine) : Decidable (positive colors) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def leafColorings (n c : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => palette.erase c

theorem leafColorings_iff {n c : ℕ} {colors : Fin n → ℕ} :
    colors ∈ leafColorings n c ↔ ∀ i, colors i ≠ c ∧ colors i ∈ palette := by
  simp [leafColorings, Fintype.mem_piFinset]

noncomputable def leafSum (n c : ℕ) : Poly :=
  ∑ colors ∈ leafColorings n c, X ^ (∑ i, colors i)

noncomputable def leafFactor (c : ℕ) : Poly := ∑ color ∈ palette.erase c, X ^ color

theorem leafSum_eq (n c : ℕ) : leafSum n c = leafFactor c ^ n := by
  rw [leafSum, leafFactor, Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro colors _
  exact (Finset.prod_pow_eq_pow_sum Finset.univ colors X).symm

noncomputable def monomialSum (leaves colors : Spine) (leaf : ℕ → ℕ → Poly) : Poly :=
  X ^ weight colors * (leaf leaves.1 colors.1 * leaf leaves.2.1 colors.2.1 *
    leaf leaves.2.2.1 colors.2.2.1 * leaf leaves.2.2.2 colors.2.2.2)

noncomputable def ordinary (leaves : Spine) : Poly :=
  ∑ colors ∈ spines, monomialSum leaves colors leafSum

noncomputable def term (leaves colors : Spine) : Poly :=
  monomialSum leaves colors fun n c => leafFactor c ^ n

theorem transfer (leaves : Spine) : ordinary leaves = ∑ colors ∈ spines, term leaves colors := by
  simp only [ordinary, monomialSum, term, leafSum_eq]

theorem spines_iff {colors : Spine} : colors ∈ spines ↔
    (colors.1 ∈ palette ∧ colors.2.1 ∈ palette ∧ colors.2.2.1 ∈ palette ∧ colors.2.2.2 ∈ palette) ∧
    colors.1 ≠ colors.2.1 ∧ colors.2.1 ≠ colors.2.2.1 ∧ colors.2.2.1 ≠ colors.2.2.2 := by
  simp [spines]

theorem spine_count : spines.card = 108 := by decide

theorem leafFactor_zero : leafFactor 0 = X * (1 + X + X ^ 2) := by
  norm_num [leafFactor, palette]
  ring

theorem leafFactor_one : leafFactor 1 = 1 + X ^ 2 + X ^ 3 := by
  norm_num [leafFactor, palette]
  ring

theorem leafFactor_two : leafFactor 2 = 1 + X + X ^ 3 := by
  norm_num [leafFactor, palette]
  ring

theorem leafFactor_three : leafFactor 3 = 1 + X + X ^ 2 := by
  norm_num [leafFactor, palette]
  ring

def jet (n : ℚ) (color degree : ℕ) : ℚ :=
  match color, degree with
  | _, 0 => 1
  | 1, 2 | 1, 3 => n
  | 1, 4 => n * (n-1) / 2
  | 1, 5 => n * (n-1)
  | 2, 1 => n
  | 2, 2 => n * (n-1) / 2
  | 2, 3 => n * (n^2-3*n+8) / 6
  | 2, 4 => n * (n-1) * (n^2-5*n+30) / 24
  | 2, 5 => n * (n-2) * (n-1) * (n^2-7*n+72) / 120
  | 3, 1 => n
  | 3, 2 => n * (n+1) / 2
  | 3, 3 => n * (n-1) * (n+4) / 6
  | 3, 4 => n * (n-1) * (n^2+7*n-6) / 24
  | 3, 5 => n * (n-2) * (n-1) * (n+1) * (n+12) / 120
  | _, _ => 0

theorem leaf_jet (n c : ℕ) (hc : 1 ≤ c ∧ c ≤ 3) :
    ∀ k ≤ 5, (leafFactor c ^ n).coeff k = jet n c k := by
  induction n with
  | zero =>
    intro k hk
    rcases hc with ⟨hlo, hhi⟩
    interval_cases c <;> interval_cases k <;> norm_num [jet, coeff_one]
  | succ n ih =>
    intro k hk
    rcases hc with ⟨hlo, hhi⟩
    have recur := pow_succ (leafFactor c) n
    interval_cases c <;>
      (conv_lhs => rw [recur]; enter [1,2]; first | rw [leafFactor_one] | rw [leafFactor_two] | rw [leafFactor_three]) <;>
      simp only [mul_add, mul_one, coeff_add]
    all_goals
      interval_cases k <;>
        norm_num [coeff_mul_X_pow', coeff_mul_X, ih, jet] <;> ring

end FourSpine

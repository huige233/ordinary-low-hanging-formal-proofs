import Invariants
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Cyclotomic

noncomputable def phi : Poly := 1 + X + X ^ 2
noncomputable def first : Poly := 1 + X ^ 2 + X ^ 3
noncomputable def second : Poly := 1 + X + X ^ 3
noncomputable def remainder : Poly := -(X ^ 2 - 3 * X + 1)

theorem phi_prime : Prime phi := by
  have ident : phi = cyclotomic 3 ℚ := by rw [cyclotomic_three]; unfold phi; ring
  rw [ident]
  exact (cyclotomic.irreducible_rat (by decide)).prime

private theorem not_dvd_const {number : ℚ} (nonzero : number ≠ 0) : ¬phi ∣ C number := by
  intro divides
  exact phi_prime.not_unit (isUnit_of_dvd_unit divides (isUnit_C.mpr nonzero.isUnit))

theorem not_dvd_of_bezout {factor left right : Poly} {number : ℚ} (nonzero : number ≠ 0)
    (eqn : phi * left + factor * right = C number) : ¬phi ∣ factor := by
  intro divides
  apply not_dvd_const nonzero
  rw [← eqn]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left divides _)

theorem coprime_X : ¬phi ∣ (X : Poly) := by
  apply not_dvd_of_bezout (left := 1) (right := -X-1) (number := 1) (by norm_num)
  rw [C_1]; unfold phi; ring

theorem coprime_first : ¬phi ∣ first := by
  apply not_dvd_of_bezout (left := -X^2-2*X+1) (right := X+2) (number := 3) (by norm_num)
  norm_num only [map_ofNat]; unfold phi first; ring

theorem coprime_second : ¬phi ∣ second := by
  apply not_dvd_of_bezout (left := X^2-2*X+2) (right := 1-X) (number := 3) (by norm_num)
  norm_num only [map_ofNat]; unfold phi second; ring

private theorem coprime_remainder : ¬phi ∣ remainder := by
  apply not_dvd_of_bezout (left := 3-X) (right := -X-1) (number := 4) (by norm_num)
  norm_num only [map_ofNat]; unfold phi remainder; ring

theorem wronskian : derivative first * second - first * derivative second = phi * remainder := by
  unfold first second phi remainder
  simp only [derivative_add, derivative_one, derivative_X, derivative_pow, Nat.reduceSub,
    Nat.cast_ofNat, map_ofNat, mul_one, pow_one, zero_add]
  ring

theorem difference_not_cube (power : ℕ) (pos : 0 < power) :
    ¬phi ^ 3 ∣ first ^ power - second ^ power := by
  obtain ⟨index, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  let gap := first ^ (index + 1) - second ^ (index + 1)
  let scalar : Poly := C (index + 1 : ℚ)
  intro divides
  have base : phi ^ 2 ∣ gap := (pow_dvd_pow phi (by decide : 2 ≤ 3)).trans divides
  have deriv : phi ^ 2 ∣ derivative gap := pow_sub_one_dvd_derivative_of_pow_dvd divides
  have relation : second * derivative gap - scalar * derivative second * gap =
      phi * (scalar * first ^ index * remainder) := by
    dsimp only [gap, scalar]
    rw [derivative_sub, derivative_pow_succ, derivative_pow_succ]
    calc
      _ = C (index+1 : ℚ) * first ^ index * (derivative first * second - first * derivative second) := by
        rw [pow_succ first, pow_succ second]; ring
      _ = _ := by rw [wronskian]; ring
  have linear : phi ^ 2 ∣ second * derivative gap - scalar * derivative second * gap :=
    dvd_sub (dvd_mul_of_dvd_right deriv _) (dvd_mul_of_dvd_right base _)
  rw [relation, pow_two, mul_dvd_mul_iff_left phi_prime.ne_zero] at linear
  rcases phi_prime.dvd_or_dvd linear with left | right
  · rcases phi_prime.dvd_or_dvd left with const | powerDvd
    · exact not_dvd_const (number := (index:ℚ)+1) (by positivity) const
    · exact coprime_first (phi_prime.dvd_of_dvd_pow powerDvd)
  · exact coprime_remainder right

private theorem split_power {left right : Poly} (i j : ℕ)
    (divides : phi ^ (i+j+1) ∣ left * right) : phi ^ (i+1) ∣ left ∨ phi ^ (j+1) ∣ right := by
  induction i generalizing left with
  | zero =>
    by_cases divisor : phi ∣ left
    · exact Or.inl (by simpa using divisor)
    · exact Or.inr (phi_prime.pow_dvd_of_dvd_mul_left _ divisor (by simpa using divides))
  | succ i ih =>
    by_cases divisor : phi ∣ left
    · obtain ⟨rest, rfl⟩ := divisor
      have reduce : phi ^ (i+j+1) ∣ rest * right := by
        rw [show i+1+j+1 = (i+j+1)+1 by omega, pow_succ', mul_assoc] at divides
        exact (mul_dvd_mul_iff_left phi_prime.ne_zero).mp divides
      rcases ih reduce with remaining | done
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left phi remaining)
      · exact Or.inr done
    · exact Or.inr ((pow_dvd_pow phi (by omega : j+1 ≤ i+1+j+1)).trans
        (phi_prime.pow_dvd_of_dvd_mul_left _ divisor divides))

noncomputable def alternating (a b : ℕ) : Poly :=
  X ^ 6 * (first ^ a * second ^ b + first ^ b * second ^ a)

theorem alternating_comm (a b : ℕ) : alternating a b = alternating b a := by
  unfold alternating; rw [add_comm]

theorem factorization (base up across : ℕ) :
    alternating (base+up+across) base - alternating (base+across) (base+up) =
      X ^ 6 * (first*second)^base * ((first ^ up-second ^ up)*(first ^ across-second ^ across)) := by
  simp only [alternating, pow_add, mul_pow]; ring

private theorem distinct_sorted {a b c d : ℕ} (hcd : d ≤ c)
    (balance : a+b=c+d) (strict : c<a) : ¬phi ^ 5 ∣ alternating a b - alternating c d := by
  let up := a-c
  let across := c-b
  have hu : 0<up := by dsimp [up]; omega
  have hv : 0<across := by dsimp [across]; omega
  have id := factorization b up across
  have aa : b+up+across=a := by dsimp [up,across]; omega
  have cc : b+across=c := by dsimp [across]; omega
  have dd : b+up=d := by dsimp [up]; omega
  rw [aa,cc,dd] at id
  intro divides
  rw [id] at divides
  have clean : ¬phi ∣ (X : Poly)^6 * (first*second)^b := by
    intro divisor
    rcases phi_prime.dvd_or_dvd divisor with xdiv | pairdiv
    · exact coprime_X (phi_prime.dvd_of_dvd_pow xdiv)
    · exact (phi_prime.dvd_or_dvd (phi_prime.dvd_of_dvd_pow pairdiv)).elim coprime_first coprime_second
  have reduced := phi_prime.pow_dvd_of_dvd_mul_left 5 clean divides
  exact (split_power 2 2 reduced).elim (difference_not_cube up hu) (difference_not_cube across hv)

theorem alternating_recovers {a b c d : ℕ} (balance : a+b=c+d)
    (divides : phi ^ 5 ∣ alternating a b - alternating c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have sort (x y : ℕ) : alternating x y = alternating (max x y) (min x y) := by
    rcases le_total x y with h | h
    · simpa only [max_eq_right h, min_eq_left h] using alternating_comm x y
    · rw [max_eq_left h, min_eq_right h]
  rw [sort a b, sort c d] at divides
  have swapped : phi ^ 5 ∣ alternating (max c d) (min c d) - alternating (max a b) (min a b) := by
    obtain ⟨factor, hf⟩ := divides
    exact ⟨-factor, by rw [mul_neg, ← hf, neg_sub]⟩
  have equalSum : max a b + min a b = max c d + min c d := by omega
  have left := fun h => distinct_sorted (show min c d ≤ max c d by omega) equalSum h divides
  have right := fun h => distinct_sorted (show min a b ≤ max a b by omega) equalSum.symm h swapped
  have eqMax : max a b = max c d := le_antisymm (le_of_not_gt left) (le_of_not_gt right)
  rcases le_total a b with ab | ab <;> rcases le_total c d with cd | cd
  · rw [max_eq_right ab, max_eq_right cd] at eqMax; omega
  · rw [max_eq_right ab, max_eq_left cd] at eqMax; omega
  · rw [max_eq_left ab, max_eq_right cd] at eqMax; omega
  · rw [max_eq_left ab, max_eq_left cd] at eqMax; omega

private def twoWords : Finset Spine := {(1,2,1,2),(2,1,2,1)}

private theorem twoWords_subset : twoWords ⊆ spines := by decide

private theorem exceptional {c : Spine} (belongs : c ∈ spines \ twoWords) :
    (c.1=0 ∨ c.1=3) ∨ (c.2.1=0 ∨ c.2.1=3) ∨
      (c.2.2.1=0 ∨ c.2.2.1=3) ∨ (c.2.2.2=0 ∨ c.2.2.2=3) := by
  rcases c with ⟨c1,c2,c3,c4⟩
  obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp belongs
  obtain ⟨⟨p1,p2,p3,p4⟩,h12,h23,h34⟩ := spines_iff.mp inside
  simp [twoWords] at outside
  simp [palette] at p1 p2 p3 p4
  dsimp only at *
  omega

private theorem special_leaf {color n bound : ℕ} (colorEq : color=0 ∨ color=3) (size : bound ≤ n) :
    phi ^ bound ∣ leafFactor color ^ n := by
  apply (pow_dvd_pow phi size).trans
  apply pow_dvd_pow_of_dvd _ n
  rcases colorEq with rfl | rfl
  · rw [leafFactor_zero]; exact dvd_mul_left _ _
  · rw [leafFactor_three]; exact dvd_refl _

private theorem term_dvd {l c : Spine} {bound : ℕ} (large : thick bound l) (belongs : c ∈ spines \ twoWords) :
    phi ^ bound ∣ term l c := by
  rcases large with ⟨l1,l2,l3,l4⟩
  unfold term monomialSum
  apply dvd_mul_of_dvd_right
  rcases exceptional belongs with h | h | h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (special_leaf h l1) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (special_leaf h l2) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (special_leaf h l3) _) _
  · exact dvd_mul_of_dvd_right (special_leaf h l4) _

theorem mod_phi_power {l : Spine} {bound : ℕ} (large : thick bound l) :
    phi ^ bound ∣ ordinary l - alternating (l.1+l.2.2.1) (l.2.1+l.2.2.2) := by
  have rem : phi ^ bound ∣ ∑ c ∈ spines \ twoWords, term l c := Finset.dvd_sum (fun _ h => term_dvd large h)
  have pair : ∑ c ∈ twoWords, term l c = alternating (l.1+l.2.2.1) (l.2.1+l.2.2.2) := by
    have nodup : (1,2,1,2) ∉ ({(2,1,2,1)} : Finset Spine) := by decide
    simp only [twoWords, Finset.sum_insert nodup, Finset.sum_singleton, term, monomialSum, weight,
      Nat.reduceAdd, show leafFactor 1 = first from leafFactor_one,
      show leafFactor 2 = second from leafFactor_two, alternating, pow_add]
    ring
  rw [transfer, ← Finset.sum_sdiff (f := term l) twoWords_subset, pair, add_sub_cancel_right]
  exact rem

theorem mod_phi_five {l : Spine} (large : thick 5 l) :
    phi ^ 5 ∣ ordinary l - alternating (l.1+l.2.2.1) (l.2.1+l.2.2.2) := mod_phi_power large

theorem imbalance_sq_of_ordinary {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (same : ordinary a = ordinary b) : imbalance a ^ 2 = imbalance b ^ 2 := by
  have equalTotal : total a=total b := by
    have e := congrArg (fun p : Poly => p.coeff 7) same
    linarith [coefficient7 ha (by decide),coefficient7 hb (by decide)]
  have balance : (a.1+a.2.2.1)+(a.2.1+a.2.2.2)=(b.1+b.2.2.1)+(b.2.1+b.2.2.2) := by
    apply (Nat.cast_inj (R := ℚ)).mp
    push_cast
    unfold total at equalTotal
    linarith
  have left := mod_phi_five ha
  have right := mod_phi_five hb
  rw [same] at left
  have cancel := dvd_sub right left
  rw [sub_sub_sub_cancel_left] at cancel
  obtain ⟨q,r⟩ | ⟨q,r⟩ := alternating_recovers balance cancel <;>
    have hq := congrArg (fun n : ℕ => (n:ℚ)) q <;>
    have hr := congrArg (fun n : ℕ => (n:ℚ)) r <;>
    push_cast at hq hr <;> unfold imbalance <;> nlinarith [hq,hr]

theorem recover_core {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (same : ordinary a = ordinary b) :
    total a = total b ∧ ends a = ends b ∧ imbalance a ^ 2 = imbalance b ^ 2 := by
  have n : total a=total b := by
    have e := congrArg (fun p : Poly => p.coeff 7) same
    linarith [coefficient7 ha (by decide),coefficient7 hb (by decide)]
  have dsq := imbalance_sq_of_ordinary ha hb same
  have left := coefficient8 ha (by decide)
  have right := coefficient8 hb (by decide)
  rw [same,n,dsq] at left
  refine ⟨n, ?_, dsq⟩
  unfold base8 at left right
  linarith

end FourSpine.Cyclotomic

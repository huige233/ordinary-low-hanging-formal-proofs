import Reconstruction
import Mathlib.Algebra.Polynomial.Derivative

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Moment

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private structure Moments (p : Poly) (mass mean variance : ℚ) : Prop where
  value : p.eval 1 = mass
  first : p.derivative.eval 1 = mass * mean
  second : p.derivative.derivative.eval 1 = mass * (mean^2 - mean + variance)

private theorem moments_mul {p q : Poly} {a b m n v w : ℚ}
    (hp : Moments p a m v) (hq : Moments q b n w) :
    Moments (p*q) (a*b) (m+n) (v+w) := by
  constructor <;> simp only [derivative_mul, derivative_add, eval_mul, eval_add,
    hp.value, hq.value, hp.first, hq.first, hp.second, hq.second] <;> ring

private theorem moments_pow {p : Poly} {a m v : ℚ} (hp : Moments p a m v) (k : ℕ) :
    Moments (p^k) (a^k) (k*m) (k*v) := by
  induction k with
  | zero => constructor <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact moments_mul ih hp

private theorem monomial_moments (k : ℕ) : Moments (X^k) 1 k 0 := by
  have hx : Moments X 1 1 0 := by constructor <;> simp
  simpa using moments_pow hx k

private def leafMean (c : ℕ) : ℚ := 2-(c:ℚ)/3

private def leafVariance (c : ℕ) : ℚ := 5/3-(2*(c:ℚ)-3)^2/9

private theorem leaf_moments {c : ℕ} (hc : c ∈ palette) :
    Moments (leafFactor c) 3 (leafMean c) (leafVariance c) := by
  simp [palette] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> constructor <;>
    norm_num [leafFactor, palette, leafMean, leafVariance, derivative_add, derivative_X_pow,
      derivative_mul, derivative_C]

private def entry (a : Spine) : Fin 4 → ℕ := ![a.1, a.2.1, a.2.2.1, a.2.2.2]

def center (a : Spine) : ℚ := 3*(total a+4)/2

private def slope (a : Spine) (i : Fin 4) : ℚ := 1 - (entry a i : ℚ)/3

private def centeredColor (c : Spine) (i : Fin 4) : ℚ := 2*(entry c i : ℚ)-3

private def shift (a c : Spine) : ℚ := (∑ i, slope a i * centeredColor c i)/2

private def leafNoise (a c : Spine) : ℚ := ∑ i, (entry a i : ℚ)*leafVariance (entry c i)

private theorem term_moments (a c : Spine) (hc : c ∈ spines) :
    Moments (term a c) (3^weight a) (center a+shift a c) (leafNoise a c) := by
  obtain ⟨⟨hc₁, hc₂, hc₃, hc₄⟩, _⟩ := spines_iff.mp hc
  have hyp := moments_mul (monomial_moments (weight c))
    (moments_mul (moments_mul (moments_mul (moments_pow (leaf_moments hc₁) a.1)
      (moments_pow (leaf_moments hc₂) a.2.1)) (moments_pow (leaf_moments hc₃) a.2.2.1))
      (moments_pow (leaf_moments hc₄) a.2.2.2))
  convert hyp using 1 <;>
    simp [pow_add, center, total, shift, slope, centeredColor, leafNoise,
      entry, leafMean, weight, Fin.sum_univ_succ] <;> ring

noncomputable def centeredSecond (p : Poly) (m : ℚ) : ℚ :=
  p.derivative.derivative.eval 1 + (1-2*m)*p.derivative.eval 1 + m^2*p.eval 1

private theorem term_centered (a c : Spine) (hc : c ∈ spines) :
    centeredSecond (term a c) (center a) = 3^weight a * (shift a c ^ 2+leafNoise a c) := by
  have ht := term_moments a c hc
  rw [centeredSecond, ht.first, ht.second, ht.value]
  ring

private theorem center_sum (a : Spine) : centeredSecond (ordinary a) (center a) =
    3^weight a * (∑ c ∈ spines, (shift a c ^ 2 + leafNoise a c)) := by
  rw [transfer]
  unfold centeredSecond
  simp only [derivative_sum, eval_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  exact fun c hc => term_centered a c hc

private def cov (i j : Fin 4) : ℤ :=
  ![![540,-180,60,-20], ![-180,540,-180,60], ![60,-180,540,-180], ![-20,60,-180,540]] i j

private theorem cov_values (i j : Fin 4) :
    (∑ c ∈ spines, centeredColor c i*centeredColor c j) = cov i j := by
  have table : ∀ s t : Fin 4, (∑ c ∈ spines, (2*(entry c s : ℤ)-3)*(2*(entry c t : ℤ)-3)) =
      cov s t := by decide
  unfold centeredColor
  exact_mod_cast table i j

private theorem variance_values (i : Fin 4) :
    (∑ c ∈ spines, leafVariance (entry c i)) = 120 := by
  have diag : cov i i = 540 := by fin_cases i <;> rfl
  change (∑ c ∈ spines, (5/3-(centeredColor c i)^2/9)) = 120
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, spine_count,
    ← Finset.sum_div, pow_two, cov_values, diag]
  norm_num

private theorem sum_shift_sq (a : Spine) :
    (∑ c ∈ spines, shift a c^2) = (∑ i, ∑ j, (slope a i*slope a j)*cov i j)/4 := by
  have expand (c : Spine) : (∑ i, slope a i*centeredColor c i)^2 =
      ∑ i, ∑ j, (slope a i*slope a j)*(centeredColor c i*centeredColor c j) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [shift, div_pow, expand, show (2:ℚ)^2=4 by norm_num, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, cov_values]

private theorem sum_leafNoise (a : Spine) :
    (∑ c ∈ spines, leafNoise a c) = ∑ i, (entry a i : ℚ)*120 := by
  unfold leafNoise
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, variance_values]

def residual (a : Spine) : ℚ := 20*splitEnds a^2-24*imbalance a*splitEnds a

def baseMoment (n h v : ℚ) : ℚ := 45*(n+8)^2 + 140*h^2 - 120*h*n - 240*h + 90*v

theorem second_moment (a : Spine) :
    9*centeredSecond (ordinary a) (center a) = 3^weight a *
    (baseMoment (total a) (ends a) (imbalance a^2) + 5*residual a) := by
  rw [center_sum, Finset.sum_add_distrib, sum_shift_sq, sum_leafNoise]
  simp [Fin.sum_univ_succ, entry, slope, cov, baseMoment, residual, total, ends, imbalance, splitEnds]
  ring

theorem residual_of_ordinary_eq {a b : Spine} (hp : ordinary a = ordinary b)
    (hn : total a = total b) (hh : ends a = ends b) (hd : imbalance a^2 = imbalance b^2) :
    residual a = residual b := by
  have hcount : weight a = weight b := by
    unfold total at hn
    unfold weight
    exact_mod_cast hn
  have hcenter : center a = center b := by rw [center, center, hn]
  have ha := second_moment a
  rw [hp, hn, hh, hd, hcount, hcenter, second_moment b] at ha
  have hpos : (0:ℚ)<3^weight b := by positivity
  have := mul_left_cancel₀ hpos.ne' ha
  linarith

private theorem total_of_eq {a b : Spine} (ha : thick 7 a) (hb : thick 7 b)
    (hp : ordinary a = ordinary b) : total a = total b := by
  have first := coefficient7 ha (by decide)
  rw [hp, coefficient7 hb (by decide)] at first
  linarith

theorem reconstruction_of_imbalance {a b : Spine} (ha : thick 7 a) (hb : thick 7 b)
    (hp : ordinary a = ordinary b) (hd : imbalance a^2 = imbalance b^2) :
    a = b ∨ a = reverse b := by
  have hn := total_of_eq ha hb hp
  have eighth := coefficient8 ha (by decide)
  rw [hp, coefficient8 hb (by decide), hn, hd] at eighth
  have hh : ends a = ends b := by unfold base8 at eighth; linarith
  have tenth := coefficient10 ha (by decide)
  rw [hp, coefficient10 hb (by decide), hn, hh, hd] at tenth
  have moment := residual_of_ordinary_eq hp hn hh hd
  unfold residual at moment
  apply coordinates_to_reversal hn hh hd <;> linarith

private theorem not_interior_bound {a : Spine} (h : ¬ interiorHeavy a) : total a ≤ 2*ends a := by
  rcases a with ⟨x,y,z,w⟩
  change ¬ x+w < y+z at h
  dsimp [total, ends]
  exact_mod_cast (show x+y+z+w ≤ 2*(x+w) by omega)

theorem seven_leaf_same_side {a b : Spine} (ha : thick 7 a) (hb : thick 7 b)
    (hp : ordinary a = ordinary b) (side : interiorHeavy a ↔ interiorHeavy b) :
    a = b ∨ a = reverse b := by
  have hn := total_of_eq ha hb hp
  have eighth := coefficient8 ha (by decide)
  have ninth := coefficient9 ha (by decide)
  rw [hp, coefficient8 hb (by decide), hn] at eighth
  rw [hp, coefficient9 hb (by decide), hn] at ninth
  unfold base8 at eighth
  unfold base9 at ninth
  have factor : (ends a-ends b)*(ends a+ends b-total b+1)=0 := by
    linear_combination -ninth/24 + ((3*total b-6)/24)*eighth
  have hh : ends a = ends b := by
    rcases mul_eq_zero.mp factor with left | right
    · exact sub_eq_zero.mp left
    by_cases interior : interiorHeavy a
    · have first := interior_bound interior
      have second := interior_bound (side.mp interior)
      rw [hn] at first
      linarith
    · have first := not_interior_bound interior
      have second := not_interior_bound (fun q => interior (side.mpr q))
      rw [hn] at first
      linarith
  apply reconstruction_of_imbalance ha hb hp
  rw [hh] at eighth
  linarith

#print axioms second_moment
#print axioms residual_of_ordinary_eq
#print axioms reconstruction_of_imbalance
#print axioms seven_leaf_same_side

end FourSpine.Moment

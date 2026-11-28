import Coefficients

namespace FourSpine

theorem recover_ends_same_side {n a b v w : ℚ}
    (side : (2*a+1 ≤ n ∧ 2*b+1 ≤ n) ∨ (n+1 ≤ 2*a ∧ n+1 ≤ 2*b))
    (e8 : v-8*a = w-8*b)
    (e9 : (3*n-6)*v+24*a^2-48*a*n+72*a = (3*n-6)*w+24*b^2-48*b*n+72*b) :
    a = b ∧ v = w := by
  have diff : (a-b)*(a+b-n+1)=0 := by
    linear_combination e9 / 24 - ((3*n-6)/24)*e8
  have same : a = b := by
    rcases mul_eq_zero.mp diff with zero | zero
    · linarith
    · rcases side with ⟨left,right⟩ | ⟨left,right⟩ <;> linarith
  exact ⟨same, by linarith⟩

theorem recover_ends {n a b v w : ℚ} (left : 2*a+1 ≤ n) (right : 2*b+1 ≤ n)
    (e8 : v-8*a = w-8*b)
    (e9 : (3*n-6)*v+24*a^2-48*a*n+72*a = (3*n-6)*w+24*b^2-48*b*n+72*b) :
    a = b ∧ v = w := recover_ends_same_side (Or.inl ⟨left,right⟩) e8 e9

theorem recover_split_ne {n h u v p q : ℚ} (different : n ≠ 2*h)
    (e10 : 144*u-192*p=144*v-192*q)
    (e11 : (240*h+960*n+1440)*u-(960*h+960*n+1920)*p=
      (240*h+960*n+1440)*v-(960*h+960*n+1920)*q) : u=v ∧ p=q := by
  have diff : (n-2*h)*(u-v)=0 := by
    linear_combination e11/240-((960*h+960*n+1920)/46080)*e10
  have same : u=v := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr different))
  exact ⟨same, by linarith⟩

theorem recover_split {n h u v p q : ℚ} (side : 2*h+1 ≤ n)
    (e10 : 144*u-192*p=144*v-192*q)
    (e11 : (240*h+960*n+1440)*u-(960*h+960*n+1920)*p=
      (240*h+960*n+1440)*v-(960*h+960*n+1920)*q) : u=v ∧ p=q :=
  recover_split_ne (by linarith : n ≠ 2*h) e10 e11

theorem joint_sign {d e u v : ℚ} (dsq : d^2=e^2) (usq : u^2=v^2) (prod : d*u=e*v) :
    (d=e ∧ u=v) ∨ (d=-e ∧ u=-v) := by
  by_cases zero : d=0
  · have ze : e=0 := by nlinarith [dsq,zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp usq with h | h
    · exact Or.inl ⟨by linarith,h⟩
    · exact Or.inr ⟨by linarith,h⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp dsq with h | h
    · left
      refine ⟨h,?_⟩
      have null : d*(u-v)=0 := by rw [← h] at prod; linear_combination prod
      exact sub_eq_zero.mp ((mul_eq_zero.mp null).resolve_left zero)
    · right
      refine ⟨h,?_⟩
      have null : d*(u+v)=0 := by rw [h] at prod ⊢; linear_combination prod
      have := (mul_eq_zero.mp null).resolve_left zero
      linarith

end FourSpine

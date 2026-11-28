import Coefficients

open Finset

namespace FourSpine

theorem conv0 (f g : ℕ → ℚ) : conv f g 0 = f 0*g 0 := by simp [conv]
theorem conv1 (f g : ℕ → ℚ) : conv f g 1 = f 0*g 1+f 1*g 0 := by
  simp [conv,Finset.sum_range_succ]
theorem conv2 (f g : ℕ → ℚ) : conv f g 2 = f 0*g 2+f 1*g 1+f 2*g 0 := by
  simp [conv,Finset.sum_range_succ]
theorem conv3 (f g : ℕ → ℚ) : conv f g 3 = f 0*g 3+f 1*g 2+f 2*g 1+f 3*g 0 := by
  simp [conv,Finset.sum_range_succ]
theorem conv4 (f g : ℕ → ℚ) : conv f g 4 = f 0*g 4+f 1*g 3+f 2*g 2+f 3*g 1+f 4*g 0 := by
  simp [conv,Finset.sum_range_succ]
theorem conv5 (f g : ℕ → ℚ) : conv f g 5 = f 0*g 5+f 1*g 4+f 2*g 3+f 3*g 2+f 4*g 1+f 5*g 0 := by
  simp [conv,Finset.sum_range_succ]

end FourSpine

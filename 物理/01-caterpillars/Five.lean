import Boundary
import Cyclotomic
import Orientation

namespace FourSpine

private theorem extreme_corrections {m w y k t : ℕ} (hw : m ≤ w) (hy : m ≤ y)
    (hk : 0 < k) (ht : 0 < t) :
    Boundary.correction m (w+3*k+t, y+t, y+2*k, w) = (if m = w then 1 else 0) ∧
    Boundary.correction m (w+3*k, y, y+2*k+t, w+t) = 2*(if m = y then 1 else 0) := by
  simp [Boundary.correction, show m ≠ w+3*k+t by omega, show m ≠ y+t by omega,
    show m ≠ y+2*k by omega, show m ≠ w+3*k by omega, show m ≠ y+2*k+t by omega,
    show m ≠ w+t by omega]

theorem five_leaf_normal_pair_distinguished (w y k t : ℕ) (hw : 5 ≤ w) (hy : 5 ≤ y)
    (hk : 0 < k) (ht : 0 < t) :
    ordinary (w+3*k+t, y+t, y+2*k, w) ≠ ordinary (w+3*k, y, y+2*k+t, w+t) := by
  let a : Spine := (w+3*k+t, y+t, y+2*k, w)
  let b : Spine := (w+3*k, y, y+2*k+t, w+t)
  intro same
  change ordinary a = ordinary b at same
  have bounds {m : ℕ} (wm : m ≤ w) (ym : m ≤ y) : thick m a ∧ thick m b := by
    dsimp [thick, a, b]
    omega
  have total_eq : total a = total b := by simp [a, b, total]; ring
  have ends_eq : ends a = ends b := by simp [a, b, ends]; ring
  have left_imbalance : imbalance a = 5*(k : ℚ) := by simp [a, imbalance]; ring
  have right_imbalance : imbalance b = 5*(k : ℚ) := by simp [b, imbalance]; ring
  have left_split : splitEnds a = 3*(k : ℚ)+t := by simp [a, splitEnds]; ring
  have right_split : splitEnds b = 3*(k : ℚ)-t := by simp [b, splitEnds]
  obtain ⟨left5, right5⟩ := bounds hw hy
  have ninth := Boundary.corrected9 left5
  rw [same, Boundary.corrected9 right5, total_eq, ends_eq, left_imbalance, right_imbalance] at ninth
  have equal_corrections : Boundary.correction 5 a = Boundary.correction 5 b := by linarith
  obtain ⟨first5, last5⟩ := extreme_corrections hw hy hk ht
  rw [show Boundary.correction 5 a = _ from first5,
    show Boundary.correction 5 b = _ from last5] at equal_corrections
  have six : 6 ≤ w ∧ 6 ≤ y := by
    split_ifs at equal_corrections <;> norm_num at equal_corrections
    omega
  obtain ⟨left6, right6⟩ := bounds six.1 six.2
  obtain ⟨first6, last6⟩ := extreme_corrections six.1 six.2 hk ht
  have tenth := Boundary.corrected10 left6
  rw [same, Boundary.corrected10 right6, total_eq, ends_eq, left_imbalance, right_imbalance,
    left_split, right_split, show Boundary.correction 6 a = _ from first6,
    show Boundary.correction 6 b = _ from last6] at tenth
  have balance : (k : ℚ)*t = (if 6 = w then 1 else 0) - 2*(if 6 = y then 1 else 0) := by
    linear_combination tenth / 192
  have positive_product : 0 < (k : ℚ)*t := by positivity
  have endpoint : 6 = w := by
    by_contra h
    rw [if_neg h] at balance
    split_ifs at balance <;> linarith
  rw [if_pos endpoint] at balance
  have product_one : (k : ℚ)*t = 1 := by split_ifs at balance <;> linarith
  have nat_one : k*t = 1 := by exact_mod_cast product_one
  have bounded : k ≤ 1 := Nat.le_of_dvd (by decide) (show k ∣ 1 from ⟨t, nat_one.symm⟩)
  have unit : k = 1 := by omega
  subst k
  simp only [one_mul] at nat_one
  subst t
  subst w
  apply Boundary.exceptional_family_distinguished y
  simpa [a, b, Nat.add_assoc] using same

theorem thick_five_reconstruct {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (same : ordinary a = ordinary b) : a = b ∨ a = reverse b :=
  Orientation.reconstruct_of_no_normal_pair ha hb same
    (Cyclotomic.imbalance_sq_of_ordinary ha hb same) five_leaf_normal_pair_distinguished

end FourSpine

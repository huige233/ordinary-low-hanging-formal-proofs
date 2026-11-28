import Cyclotomic
import Moment

namespace FourSpine

theorem thick_seven_reconstruct {a b : Spine} (ha : thick 7 a) (hb : thick 7 b)
    (same : ordinary a = ordinary b) : a = b ∨ a = reverse b := by
  have weaken {s : Spine} (h : thick 7 s) : thick 5 s := by
    unfold thick at h ⊢
    omega
  exact Moment.reconstruction_of_imbalance ha hb same
    (Cyclotomic.imbalance_sq_of_ordinary (weaken ha) (weaken hb) same)

end FourSpine

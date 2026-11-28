import Moment

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Orientation

theorem reverse_twice (a : Spine) : reverse (reverse a) = a := rfl

private def reversal : Spine ↪ Spine := ⟨reverse, fun _ _ h => congrArg reverse h⟩

private theorem reverse_sum (f : Spine → Poly) :
    (∑ c ∈ spines, f (reverse c)) = ∑ c ∈ spines, f c := by
  have closed : spines.map reversal = spines := by decide
  simpa only [Finset.sum_map, reversal, Function.Embedding.coeFn_mk] using
    congrArg (fun s : Finset Spine => ∑ c ∈ s, f c) closed

theorem ordinary_reverse (a : Spine) : ordinary (reverse a) = ordinary a := by
  rw [transfer, transfer, ← reverse_sum (fun c => term (reverse a) c)]
  apply Finset.sum_congr rfl
  intro c _
  simp only [term, monomialSum, reverse, weight, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc, mul_comm, mul_left_comm, mul_assoc]

private theorem imbalance_reverse (a : Spine) : imbalance (reverse a) = -imbalance a := by
  simp only [imbalance, reverse]
  ring

private def orient (a : Spine) : Spine := if 0 ≤ imbalance a then a else reverse a

private theorem orient_poly (a : Spine) : ordinary (orient a) = ordinary a := by
  unfold orient
  split <;> simp [ordinary_reverse]

private theorem orient_imbalance (a : Spine) : imbalance (orient a) = |imbalance a| := by
  unfold orient
  split
  · rename_i h; rw [abs_of_nonneg h]
  · rename_i h; rw [imbalance_reverse, abs_of_neg (lt_of_not_ge h)]

private theorem orient_thick {a : Spine} (h : thick 5 a) : thick 5 (orient a) := by
  unfold orient
  split
  · exact h
  · exact ⟨h.2.2.2,h.2.2.1,h.2.1,h.1⟩

private theorem reverse_left {a b : Spine} : reverse a = b ↔ a = reverse b :=
  ⟨fun h => congrArg reverse h, fun h => congrArg reverse h⟩

private theorem undo_orientation {a b : Spine}
    (h : orient a = orient b ∨ orient a = reverse (orient b)) : a = b ∨ a = reverse b := by
  unfold orient at h
  split_ifs at h <;> (try simp only [reverse_left, reverse_twice] at h) <;> tauto

def NormalPair (w y k t : ℕ) : Spine × Spine :=
  ((w+3*k+t, y+t, y+2*k, w), (w+3*k, y, y+2*k+t, w+t))

theorem normal_form_of_order {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (hn : total a = total b) (hh : ends a = ends b) (hd : imbalance a = imbalance b)
    (pos : 0 < imbalance a) (order : splitEnds b < splitEnds a)
    (hp : ordinary a = ordinary b) :
    ∃ w y k t : ℕ, 5 ≤ w ∧ 5 ≤ y ∧ 0 < k ∧ 0 < t ∧ (a,b) = NormalPair w y k t := by
  have moment := Moment.residual_of_ordinary_eq hp hn hh (congrArg (fun n : ℚ => n^2) hd)
  unfold Moment.residual at moment
  rw [← hd] at moment
  have factor : (splitEnds a-splitEnds b)*(5*(splitEnds a+splitEnds b)-6*imbalance a)=0 := by
    linear_combination moment/4
  have line := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr order.ne'))
  obtain ⟨x,y,z,w⟩ := a
  obtain ⟨x',y',z',w'⟩ := b
  simp only [total, ends, imbalance, splitEnds] at hn hh hd pos order line
  have en : x+y+z+w = x'+y'+z'+w' := by exact_mod_cast hn
  have eh : x+w = x'+w' := by exact_mod_cast hh
  have ed : (x:ℤ)+z-y-w = (x':ℤ)+z'-y'-w' := by exact_mod_cast hd
  have positive : (0:ℤ) < (x:ℤ)+z-y-w := by exact_mod_cast pos
  have sorted : (x':ℤ)-w' < (x:ℤ)-w := by exact_mod_cast order
  have balance : 5*((x:ℤ)-w+((x':ℤ)-w')) = 6*((x:ℤ)+z-y-w) := by exact_mod_cast line
  refine ⟨w, y', x'+y'-(w+z), x-x', ha.2.2.2, hb.2.1, ?_, ?_, ?_⟩
  all_goals try simp only [NormalPair, Prod.mk.injEq, and_true, true_and]
  all_goals omega

private theorem oriented_reconstruction {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (hp : ordinary a = ordinary b) (hd : imbalance a = imbalance b) (nonneg : 0 ≤ imbalance a)
    (exclude : ∀ w y k t : ℕ, 5 ≤ w → 5 ≤ y → 0 < k → 0 < t →
      ordinary (w+3*k+t, y+t, y+2*k, w) ≠ ordinary (w+3*k, y, y+2*k+t, w+t)) :
    a = b ∨ a = reverse b := by
  have seventh := coefficient7 ha (by decide)
  rw [hp, coefficient7 hb (by decide)] at seventh
  have hn : total a = total b := by linarith
  have dsq : imbalance a^2 = imbalance b^2 := congrArg (fun n : ℚ => n^2) hd
  have eighth := coefficient8 ha (by decide)
  rw [hp, coefficient8 hb (by decide), hn, dsq] at eighth
  have hh : ends a = ends b := by unfold base8 at eighth; linarith
  by_cases dz : imbalance a = 0
  · have bz : imbalance b = 0 := hd ▸ dz
    have moment := Moment.residual_of_ordinary_eq hp hn hh dsq
    simp only [Moment.residual, dz, bz, mul_zero, zero_mul, sub_zero] at moment
    apply coordinates_to_reversal hn hh dsq (by linarith)
    rw [dz,bz,zero_mul,zero_mul]
  have pos : 0 < imbalance a := lt_of_le_of_ne nonneg (fun h => dz h.symm)
  have impossible {u v : Spine} (eq : ordinary u = ordinary v)
      (form : ∃ w y k t : ℕ, 5 ≤ w ∧ 5 ≤ y ∧ 0 < k ∧ 0 < t ∧ (u,v) = NormalPair w y k t) : False := by
    obtain ⟨w,y,k,t,hw,hy,hk,ht,hpair⟩ := form
    have left := congrArg Prod.fst hpair
    have right := congrArg Prod.snd hpair
    exact exclude w y k t hw hy hk ht ((congrArg ordinary left).symm.trans (eq.trans (congrArg ordinary right)))
  rcases lt_trichotomy (splitEnds b) (splitEnds a) with less | same | greater
  · exact False.elim (impossible hp (normal_form_of_order ha hb hn hh hd pos less hp))
  · exact Or.inl (coordinates_injective hn hh hd same.symm)
  · exact False.elim (impossible hp.symm
      (normal_form_of_order hb ha hn.symm hh.symm hd.symm (hd ▸ pos) greater hp.symm))

theorem reconstruct_of_no_normal_pair {a b : Spine} (ha : thick 5 a) (hb : thick 5 b)
    (hp : ordinary a = ordinary b) (hd : imbalance a^2 = imbalance b^2)
    (exclude : ∀ w y k t : ℕ, 5 ≤ w → 5 ≤ y → 0 < k → 0 < t →
      ordinary (w+3*k+t, y+t, y+2*k, w) ≠ ordinary (w+3*k, y, y+2*k+t, w+t)) :
    a = b ∨ a = reverse b := by
  apply undo_orientation
  apply oriented_reconstruction (orient_thick ha) (orient_thick hb) _ _ _ exclude
  · rw [orient_poly, orient_poly, hp]
  · rw [orient_imbalance, orient_imbalance]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with same | negated
    · rw [same]
    · rw [negated, abs_neg]
  · rw [orient_imbalance]
    exact abs_nonneg _

#print axioms ordinary_reverse
#print axioms normal_form_of_order
#print axioms reconstruct_of_no_normal_pair

end FourSpine.Orientation

import Invariants
import Inversion

namespace FourSpine

def reverse (l : Spine) : Spine := (l.2.2.2,l.2.2.1,l.2.1,l.1)

def interiorHeavy (l : Spine) : Prop := l.1+l.2.2.2 < l.2.1+l.2.2.1

def endHeavy (l : Spine) : Prop := l.2.1+l.2.2.1 < l.1+l.2.2.2

theorem interior_bound {l : Spine} (h : interiorHeavy l) : 2*ends l+1 ≤ total l := by
  rcases l with ⟨x,y,z,w⟩
  change x+w<y+z at h
  dsimp [total,ends]
  exact_mod_cast (show 2*(x+w)+1≤x+y+z+w by omega)

theorem end_bound {l : Spine} (h : endHeavy l) : total l+1 ≤ 2*ends l := by
  rcases l with ⟨x,y,z,w⟩
  change y+z<x+w at h
  dsimp [total,ends]
  exact_mod_cast (show x+y+z+w+1≤2*(x+w) by omega)

theorem coordinates_injective {a b : Spine} (n : total a=total b) (h : ends a=ends b)
    (d : imbalance a=imbalance b) (u : splitEnds a=splitEnds b) : a=b := by
  rcases a with ⟨x,y,z,w⟩
  rcases b with ⟨x',y',z',w'⟩
  simp only [total,ends,imbalance,splitEnds] at n h d u
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals apply (Nat.cast_inj (R := ℚ)).mp; linarith

theorem coordinates_to_reversal {a b : Spine} (n : total a=total b) (h : ends a=ends b)
    (dsq : (imbalance a)^2=(imbalance b)^2) (usq : (splitEnds a)^2=(splitEnds b)^2)
    (prod : imbalance a*splitEnds a=imbalance b*splitEnds b) : a=b ∨ a=reverse b := by
  rcases joint_sign dsq usq prod with ⟨de,ue⟩ | ⟨de,ue⟩
  · exact Or.inl (coordinates_injective n h de ue)
  · right
    apply coordinates_injective
    · rw [n]; unfold total reverse; dsimp; ring
    · rw [h]; unfold ends reverse; dsimp; ring
    · rw [de]; unfold imbalance reverse; dsimp; ring
    · rw [ue]; unfold splitEnds reverse; dsimp; ring

theorem five_coefficients_same_side {a b : Spine} (ha : thick 8 a) (hb : thick 8 b)
    (side : (interiorHeavy a ∧ interiorHeavy b) ∨ (endHeavy a ∧ endHeavy b))
    (e : ∀ k, 7 ≤ k → k ≤ 11 → (ordinary a).coeff k=(ordinary b).coeff k) :
    a=b ∨ a=reverse b := by
  have n : total b=total a := by
    linarith [coefficient7 ha (by decide),coefficient7 hb (by decide),e 7 (by decide) (by decide)]
  have e8 : base8 (total a) (ends a) ((imbalance a)^2)=base8 (total a) (ends b) ((imbalance b)^2) := by
    rw [← coefficient8 ha (by decide),← n,← coefficient8 hb (by decide),e 8 (by decide) (by decide)]
  have e9 : base9 (total a) (ends a) ((imbalance a)^2)=base9 (total a) (ends b) ((imbalance b)^2) := by
    rw [← coefficient9 ha (by decide),← n,← coefficient9 hb (by decide),e 9 (by decide) (by decide)]
  have bounds : (2*ends a+1 ≤ total a ∧ 2*ends b+1 ≤ total a) ∨
      (total a+1 ≤ 2*ends a ∧ total a+1 ≤ 2*ends b) := by
    rcases side with ⟨sa,sb⟩ | ⟨sa,sb⟩
    · exact Or.inl ⟨interior_bound sa, n ▸ interior_bound sb⟩
    · exact Or.inr ⟨end_bound sa, n ▸ end_bound sb⟩
  have different : total a ≠ 2*ends a := by
    rcases bounds with ⟨sa,_⟩ | ⟨sa,_⟩ <;> linarith
  obtain ⟨h,dsq⟩ := recover_ends_same_side (v := (imbalance a)^2) (w := (imbalance b)^2) bounds
    (by unfold base8 at e8; linarith) (by unfold base9 at e9; linear_combination e9)
  have a10 := coefficient10 ha (by decide)
  have b10 := coefficient10 hb (by decide)
  have a11 := coefficient11 ha (by decide)
  have b11 := coefficient11 hb (by decide)
  rw [n,← h,← dsq] at b10 b11
  rw [e 10 (by decide) (by decide)] at a10
  rw [e 11 (by decide) (by decide)] at a11
  obtain ⟨usq,pr⟩ := recover_split_ne (u := (splitEnds a)^2) (v := (splitEnds b)^2)
    (p := imbalance a*splitEnds a) (q := imbalance b*splitEnds b) different (by linear_combination b10-a10)
    (by linear_combination b11-a11)
  exact coordinates_to_reversal n.symm h dsq usq pr

theorem five_coefficients_reconstruct {a b : Spine} (ha : thick 8 a) (hb : thick 8 b)
    (sa : interiorHeavy a) (sb : interiorHeavy b)
    (e : ∀ k, 7 ≤ k → k ≤ 11 → (ordinary a).coeff k=(ordinary b).coeff k) :
    a=b ∨ a=reverse b := five_coefficients_same_side ha hb (Or.inl ⟨sa,sb⟩) e

theorem four_spine_reconstruction {a b : Spine} (ha : thick 8 a) (hb : thick 8 b)
    (sa : interiorHeavy a) (sb : interiorHeavy b) (e : ordinary a=ordinary b) :
    a=b ∨ a=reverse b := five_coefficients_reconstruct ha hb sa sb (fun _ _ _ => by rw [e])

end FourSpine

import Invariants

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Boundary

private def zeroWords : Finset Spine := spines.filter (fun c => ¬ positive c)

private def lightWords : Finset Spine := zeroWords.filter (fun c => minWeight (4,4,4,4) c ≤ 8)

private theorem lightWords_eq : lightWords =
    {(0,1,2,1), (1,0,1,2), (1,0,2,1), (1,2,0,1), (1,2,1,0), (2,1,0,1)} := by decide

private theorem beyond_leading {a c : Spine} {b : ℕ} (ha : thick b a) (hb : 4 ≤ b)
    (hz : c ∈ zeroWords) (hother : c ∉ lightWords) : b + 4 < minWeight a c := by
  have hlarge : 8 < minWeight (4,4,4,4) c := by
    by_contra! h
    exact hother (Finset.mem_filter.mpr ⟨hz,h⟩)
  have hzero := (Finset.mem_filter.mp hz).2
  rcases ha with ⟨h1,h2,h3,h4⟩
  dsimp [minWeight, cost] at hlarge ⊢
  dsimp [positive] at hzero
  split_ifs at * <;> omega

private theorem rem_at_zero {c : ℕ} (hc : c ∈ palette) : (remFactor c).eval 0 = 1 := by
  simp [palette] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num [remFactor, leafFactor_one, leafFactor_two, leafFactor_three]

private theorem coefficient_at_start (a c : Spine) (hc : c ∈ spines) (k : ℕ)
    (hk : k ≤ minWeight a c) : (term a c).coeff k = if k = minWeight a c then 1 else 0 := by
  have fac : term a c = X ^ minWeight a c * (remFactor c.1 ^ a.1 * remFactor c.2.1 ^ a.2.1 *
      remFactor c.2.2.1 ^ a.2.2.1 * remFactor c.2.2.2 ^ a.2.2.2) := by
    simp only [term, monomialSum, minWeight, pow_add, split_factor]
    ring
  rw [fac, coeff_X_pow_mul']
  by_cases he : k = minWeight a c
  · subst k
    obtain ⟨⟨h1,h2,h3,h4⟩, _⟩ := spines_iff.mp hc
    simp [coeff_zero_eq_eval_zero, rem_at_zero h1, rem_at_zero h2, rem_at_zero h3, rem_at_zero h4]
  · simp [he, show ¬ minWeight a c ≤ k by omega]

def correction (b : ℕ) (a : Spine) : ℚ :=
  (if b = a.1 then 1 else 0) + 2 * (if b = a.2.1 then 1 else 0) +
    2 * (if b = a.2.2.1 then 1 else 0) + (if b = a.2.2.2 then 1 else 0)

theorem first_zero_correction {a : Spine} {b : ℕ} (ha : thick b a) (hb : 4 ≤ b) :
    (ordinary a).coeff (b+4) = (∑ c ∈ restricted, (term a c).coeff (b+4)) + correction b a := by
  rw [transfer, finset_sum_coeff]
  have decomp := Finset.sum_filter_add_sum_filter_not spines positive (fun c => (term a c).coeff (b+4))
  change (∑ c ∈ restricted, (term a c).coeff (b+4)) +
    (∑ c ∈ zeroWords, (term a c).coeff (b+4)) = _ at decomp
  rw [← decomp]
  congr 1
  calc
    ∑ c ∈ zeroWords, (term a c).coeff (b+4) = ∑ c ∈ lightWords, (term a c).coeff (b+4) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hz hn
      obtain ⟨factor,eqn⟩ := minWeight_dvd a c
      rw [eqn, coeff_X_pow_mul', if_neg (by have := beyond_leading ha hb hz hn; omega)]
    _ = ∑ c ∈ lightWords, (if b+4 = minWeight a c then (1:ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
      apply coefficient_at_start a c hp
      have h := high_of_zero ha hb (k:=b+3) (by omega) hp hn
      omega
    _ = correction b a := by
      rw [lightWords_eq]
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
      simp [minWeight, weight, cost, correction, Nat.add_comm]
      split_ifs <;> norm_num

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem corrected_nine {a : Spine} (ha : thick 5 a) :
    24*((ordinary a).coeff 9 - correction 5 a) = base9 (total a) (ends a) (imbalance a ^ 2) := by
  have start := first_zero_correction ha (by decide)
  change (ordinary a).coeff 9 = _ at start
  rw [start, add_sub_cancel_right]
  rw [Finset.sum_congr rfl (fun c hc => termJet_eq (l:=a) hc (by decide : 9 ≤ 11))]
  expand_jet

private theorem corrected_ten {a : Spine} (ha : thick 6 a) :
    192*((ordinary a).coeff 10 - correction 6 a) = base10 (total a) (ends a) (imbalance a^2) +
        144*(splitEnds a)^2 - 192*imbalance a*splitEnds a := by
  have start := first_zero_correction ha (by decide)
  change (ordinary a).coeff 10 = _ at start
  rw [start, add_sub_cancel_right]
  rw [Finset.sum_congr rfl (fun c hc => termJet_eq (l:=a) hc (by decide : 10 ≤ 11))]
  expand_jet

theorem corrected9 {a : Spine} (ha : thick 5 a) :
    24*(ordinary a).coeff 9 = base9 (total a) (ends a) (imbalance a^2) + 24*correction 5 a := by
  linarith [corrected_nine ha]

theorem corrected10 {a : Spine} (ha : thick 6 a) :
    192*(ordinary a).coeff 10 = base10 (total a) (ends a) (imbalance a^2) +
      144*(splitEnds a)^2 - 192*imbalance a*splitEnds a + 192*correction 6 a := by
  linarith [corrected_ten ha]

private def leafAtSeven (c : ℕ) : ℕ := ∑ d ∈ palette.erase c, 7 ^ d

private def scoreSeven (a : Spine) : ℕ := ∑ c ∈ spines,
  7 ^ weight c * (leafAtSeven c.1 ^ a.1 * leafAtSeven c.2.1 ^ a.2.1 *
    leafAtSeven c.2.2.1 ^ a.2.2.1 * leafAtSeven c.2.2.2 ^ a.2.2.2)

private theorem eval_seven (a : Spine) : (ordinary a).eval 7 = (scoreSeven a : ℚ) := by
  simp [transfer, scoreSeven, term, monomialSum, leafFactor, leafAtSeven, eval_finset_sum]

private def leafResidue (c : ℕ) : ZMod 11 := leafAtSeven c

private def residue (a : Spine) : ZMod 11 := ∑ c ∈ spines,
  7 ^ weight c * (leafResidue c.1 ^ a.1 * leafResidue c.2.1 ^ a.2.1 *
    leafResidue c.2.2.1 ^ a.2.2.1 * leafResidue c.2.2.2 ^ a.2.2.2)

private theorem residue_eq (a : Spine) : (scoreSeven a : ZMod 11) = residue a := by
  simp [scoreSeven, residue, leafResidue]

private theorem periodic (c n : ℕ) (hc : c ∈ palette) :
    leafResidue c ^ n = leafResidue c ^ (n % 10) := by
  have cycle : leafResidue c ^ 10 = 1 := by
    simp [palette] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  conv_lhs => rw [← Nat.mod_add_div n 10]
  rw [pow_add, pow_mul, cycle, one_pow, mul_one]

private theorem periodic_middle (x y z w j : ℕ) :
    residue (x,j+y,j+z,w) = residue (x,j%10+y,j%10+z,w) := by
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨⟨_, h2, h3, _⟩, _⟩ := spines_iff.mp hc
  simp only [pow_add, Prod.fst, Prod.snd]
  rw [periodic c.2.1 j h2, periodic c.2.2.1 j h3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem residues_differ : ∀ j : Fin 10,
    residue (10,j.val+1,j.val+2,6) ≠ residue (9,j.val,j.val+3,7) := by decide

theorem exceptional_family_distinguished (j : ℕ) :
    ordinary (10,j+1,j+2,6) ≠ ordinary (9,j,j+3,7) := by
  intro same
  have rational := congrArg (eval (7 : ℚ)) same
  simp only [eval_seven] at rational
  have natural := (Nat.cast_inj (R := ℚ)).mp rational
  have reduced := congrArg (fun n : ℕ => (n : ZMod 11)) natural
  simp only [residue_eq] at reduced
  have first := periodic_middle 10 1 2 6 j
  have second := periodic_middle 9 0 3 7 j
  simp only [Nat.add_zero] at second
  exact residues_differ ⟨j % 10, by omega⟩ (first.symm.trans (reduced.trans second))

#print axioms first_zero_correction
#print axioms corrected9
#print axioms corrected10
#print axioms exceptional_family_distinguished

end FourSpine.Boundary

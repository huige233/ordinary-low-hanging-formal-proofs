import Census

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Thin

private def base (c : ℕ) : ℚ :=
  if c = 0 then 14 else if c = 1 then 13 else if c = 2 then 11 else 7

private theorem base_pos (c : ℕ) : 0 < base c := by
  unfold base
  repeat (first | split | norm_num)

private theorem eval_base {c : ℕ} (hc : c ∈ palette) : (leafFactor c).eval 2 = base c := by
  simp [palette] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num [base, leafFactor, palette]

private def flip (c : Spine) : Spine := (c.2.2.2, c.2.2.1, c.2.1, c.1)

private def flipEmbedding : Spine ↪ Spine := ⟨flip, fun a b h => by
  have eq := congrArg flip h
  exact eq⟩

private theorem flip_sum (f : Spine → ℚ) : ∑ c ∈ spines, f (flip c) = ∑ c ∈ spines, f c := by
  have closed : spines.map flipEmbedding = spines := by decide
  simpa only [Finset.sum_map, flipEmbedding, Function.Embedding.coeFn_mk] using
    congrArg (fun s : Finset Spine => ∑ c ∈ s, f c) closed

private def innerWeight (t : ℕ) (c : Spine) : ℚ :=
  2 ^ weight c * base c.2.1 ^ t * base c.2.2.1 ^ t

private theorem innerWeight_pos (t : ℕ) (c : Spine) : 0 < innerWeight t c :=
  mul_pos (mul_pos (pow_pos (by decide : (0 : ℚ) < 2) _) (pow_pos (base_pos _) _)) (pow_pos (base_pos _) _)

private theorem flip_weight (t : ℕ) (c : Spine) : innerWeight t (flip c) = innerWeight t c := by
  simp only [innerWeight, flip, weight, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    mul_assoc, mul_left_comm, mul_comm]

private noncomputable def sample (x t w : ℕ) : ℚ := (ordinary (x,t,t,w)).eval 2

private theorem sample_sum (x t w : ℕ) : sample x t w =
    ∑ c ∈ spines, innerWeight t c * (base c.1 ^ x * base c.2.2.2 ^ w) := by
  rw [sample, transfer, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := spines_iff.mp hc
  simp [term, monomialSum, innerWeight, eval_base h1, eval_base h2, eval_base h3, eval_base h4]
  ring

private theorem sample_flip (x t w : ℕ) : sample x t w = sample w t x := by
  simp only [sample_sum]
  rw [← flip_sum (fun c => innerWeight t c * (base c.1 ^ x * base c.2.2.2 ^ w))]
  apply Finset.sum_congr rfl
  intro c _
  rw [flip_weight]
  simp only [flip, mul_comm]

private def pairTerm (r s : ℚ) (x w : ℕ) := r ^ x * s ^ w + r ^ w * s ^ x

private theorem double_sample (x t w : ℕ) : 2 * sample x t w =
    ∑ c ∈ spines, innerWeight t c * pairTerm (base c.1) (base c.2.2.2) x w := by
  calc
    _ = sample x t w + sample w t x := by rw [← sample_flip x t w, two_mul]
    _ = _ := by simp only [sample_sum, ← Finset.sum_add_distrib, pairTerm, mul_add]

private theorem pair_diff (r s : ℚ) (u d k : ℕ) :
    pairTerm r s (u+d+d+k) u - pairTerm r s (u+d+k) (u+d) =
      (r*s)^u * ((r^d-s^d) * (r^(d+k)-s^(d+k))) := by
  simp only [pairTerm, pow_add, mul_pow]
  ring

private theorem pair_spread (r s : ℚ) (hr : 0 < r) (hs : 0 < s) (u d k : ℕ) :
    pairTerm r s (u+d+k) (u+d) ≤ pairTerm r s (u+d+d+k) u := by
  rw [← sub_nonneg, pair_diff]
  apply mul_nonneg (pow_nonneg (mul_nonneg hr.le hs.le) _)
  rcases le_total r s with h | h
  · apply mul_nonneg_of_nonpos_of_nonpos <;> apply sub_nonpos.mpr <;> exact pow_le_pow_left hr.le h _
  · apply mul_nonneg <;> apply sub_nonneg.mpr <;> exact pow_le_pow_left hs.le h _

private theorem pair_spread_strict (u d k : ℕ) (hd : 0 < d) :
    pairTerm 14 7 (u+d+k) (u+d) < pairTerm 14 7 (u+d+d+k) u := by
  rw [← sub_pos, pair_diff]
  apply mul_pos (pow_pos (by norm_num) _)
  apply mul_pos <;> apply sub_pos.mpr <;> apply pow_lt_pow_left (by norm_num) (by norm_num) <;> omega

private theorem spread (t u d k : ℕ) (hd : 0 < d) :
    sample (u+d+k) t (u+d) < sample (u+d+d+k) t u := by
  suffices h : 2 * sample (u+d+k) t (u+d) < 2 * sample (u+d+d+k) t u by linarith
  rw [double_sample, double_sample]
  apply Finset.sum_lt_sum
  · intro c _
    exact mul_le_mul_of_nonneg_left (pair_spread _ _ (base_pos _) (base_pos _) u d k) (innerWeight_pos _ _).le
  · refine ⟨(0,1,2,3), by decide, mul_lt_mul_of_pos_left ?_ (innerWeight_pos _ _)⟩
    exact pair_spread_strict u d k hd

private theorem sorted_lt {x w x' w' t : ℕ} (hw : w ≤ x) (endpoints : x+w = x'+w') (less : w' < w) :
    sample x t w < sample x' t w' := by
  let d := w - w'
  let k := x - w
  have h1 : w' + d + k = x := by dsimp [d,k]; omega
  have h2 : w' + d = w := by dsimp [d]; omega
  have h3 : w' + d + d + k = x' := by dsimp [d,k]; omega
  have estimate := spread t w' d k (by dsimp [d]; omega)
  rw [h3,h1,h2] at estimate
  exact estimate

private theorem sorted_recover {x w x' w' t : ℕ} (left : w ≤ x) (right : w' ≤ x')
    (ends : x+w=x'+w') (scores : sample x t w = sample x' t w') : x=x' ∧ w=w' := by
  rcases lt_trichotomy w w' with h | h | h
  · exact False.elim ((sorted_lt (t:=t) right ends.symm h).ne scores.symm)
  · exact ⟨by omega, h⟩
  · exact False.elim ((sorted_lt (t:=t) left ends h).ne scores)

theorem two_evaluations_reconstruct {x w x' w' t : ℕ}
    (one : (ordinary (x,t,t,w)).eval 1 = (ordinary (x',t,t,w')).eval 1)
    (two : (ordinary (x,t,t,w)).eval 2 = (ordinary (x',t,t,w')).eval 2) :
    (x=x' ∧ w=w') ∨ (x=w' ∧ w=x') := by
  simp only [Census.count_at_one] at one
  have powers : (3 : ℕ)^(x+t+t+w) = 3^(x'+t+t+w') := by
    exact_mod_cast (show (3 : ℚ)^(x+t+t+w) = 3^(x'+t+t+w') by linarith)
  have total := Nat.pow_right_injective (by decide : 2 ≤ 3) powers
  change sample x t w = sample x' t w' at two
  rcases le_total w x with hw | hw <;> rcases le_total w' x' with hw' | hw'
  · exact Or.inl (sorted_recover hw hw' (by omega) two)
  · exact Or.inr (sorted_recover hw hw' (by omega) (two.trans (sample_flip x' t w')))
  · obtain ⟨h1,h2⟩ := sorted_recover hw hw' (by omega) ((sample_flip x t w).symm.trans two)
    exact Or.inr ⟨h2,h1⟩
  · obtain ⟨h1,h2⟩ := sorted_recover hw hw' (by omega) ((sample_flip x t w).symm.trans (two.trans (sample_flip x' t w')))
    exact Or.inl ⟨h2,h1⟩

theorem equal_middle_reconstruct {x w x' w' t : ℕ} (same : ordinary (x,t,t,w) = ordinary (x',t,t,w')) :
    (x=x' ∧ w=w') ∨ (x=w' ∧ w=x') :=
  two_evaluations_reconstruct (congrArg (eval (1 : ℚ)) same) (congrArg (eval (2 : ℚ)) same)

theorem two_evaluations_iff (x w x' w' t : ℕ) :
    ((ordinary (x,t,t,w)).eval 1 = (ordinary (x',t,t,w')).eval 1 ∧
     (ordinary (x,t,t,w)).eval 2 = (ordinary (x',t,t,w')).eval 2) ↔
      (x=x' ∧ w=w') ∨ (x=w' ∧ w=x') := by
  constructor
  · rintro ⟨one,two⟩
    exact two_evaluations_reconstruct one two
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    · refine ⟨?_, sample_flip _ _ _⟩
      simp only [Census.count_at_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

#print axioms two_evaluations_reconstruct
#print axioms equal_middle_reconstruct
#print axioms two_evaluations_iff

end FourSpine.Thin

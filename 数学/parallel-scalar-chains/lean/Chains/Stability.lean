import Chains.JointBase
import Chains.Rigidity

namespace Chains.Stability

theorem atSeven_binary (s : Bool) (d : Fin 33) (pos : 0 < d.val) :
    atSeven s d = 12 - (List.range 5).countP (d.val-1).testBit -
      (if !s then 0 else if d.val = 17 then 2 else if d.val ∈ [9,18,25] then 1 else 0) := by
  revert s d
  decide +kernel

private theorem start_bound (run : Run s width 6 work stock) (i j : Fin 34)
    (left : 64-i.val ∈ stock) (right : 64-j.val ∈ stock) : pairCredit s i j ≤ work := by
  by_cases special : j.val = 1
  · rw [special] at right ⊢
    rcases Nat.lt_or_ge i.val 2 with small|large
    · have casesI : i.val = 0 ∨ i.val = 1 := by omega
      rcases casesI with hi|hi
      · rw [hi] at left ⊢
        have cost : pairCredit s 0 1 = 11 := by cases s <;> decide
        rw [cost]
        by_cases smallWork : work ≤ 11
        · exact Nat.le_of_eq (pair_rigid run (by decide) left right smallWork).1.symm
        · omega
      · rw [hi]
        have cost : pairCredit s 1 1 = 10 := by cases s <;> decide
        rw [cost]
        by_cases smallWork : work ≤ 10
        · exact Nat.le_of_eq (mersenne_rigid (r := 5) run (by decide) right smallWork).1.symm
        · omega
    · have zero : ∀ (mode : Bool) (v : Fin 34), 2 ≤ v.val → pairCredit mode v 1 = 0 := by decide
      simp [zero s i large]
  · exact Joint.six_of_check (Joint.checked s) run i j special left right

private def supports (s : Bool) (inputs : List Nat) (threshold charge : Nat) :=
  inputs.any fun x => inputs.any fun y =>
    0 < pairCredit s x y && threshold ≤ pairCredit s x y + charge

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem closed (s : Bool) (i j : Fin 34) (pos : 0 < pairCredit s i j)
    (a : Fin (i.val+1)) (b : Fin (j.val+1)) (oa : a.val ≤ i.val-a.val)
    (ob : b.val ≤ j.val-b.val) (consistent : i = j → a.val = b.val) :
    supports s [a.val,i.val-a.val,b.val,j.val-b.val] (pairCredit s i j + 2) (gatesNeeded i j) := by
  revert s i j
  decide +kernel

private theorem last_split (s : Bool) (d : Fin 34) (pos : 0 < d.val) (a : Fin (d.val+1))
    (ordered : a.val ≤ d.val-a.val) :
    0 < pairCredit s a.val (d.val-a.val) ∧ atSeven s d ≤ pairCredit s a.val (d.val-a.val) + 1 := by
  revert s d
  decide +kernel

private theorem fresh_gate (prior : Run s width r w old) (legal : ∀ v ∈ batch, Gate s old v)
    (hit : 2^(r+1)-d ∈ batch ++ old) (lim : d < 2^r) :
    2^(r+1)-d ∈ batch ∧ Gate s old (2^(r+1)-d) := by
  have fresh := (List.mem_append.mp hit).resolve_right (fun h => by
    have bound := (bounds prior h).2
    rw [Nat.pow_succ] at bound
    omega)
  exact ⟨fresh,legal _ fresh⟩

theorem pair_lower (run : Run s width k work stock) (hk : 6 ≤ k) (i j : Fin 34)
    (pos : 0 < pairCredit s i j) (left : 2^k-i.val ∈ stock) (right : 2^k-j.val ∈ stock) :
    pairCredit s i j + 2*(k-6) ≤ work := by
  induction run generalizing i j with
  | start => omega
  | @step r w old prior batch legal fits ih =>
    by_cases base : r = 5
    · subst r
      exact start_bound (.step prior batch legal fits) i j left right
    · have hr : 6 ≤ r := by omega
      have cap : 64 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have split (d : Fin 34) (h : 2^(r+1)-d.val ∈ batch ++ old) :=
        deficit_parents prior (by have := d.isLt; omega : d.val < 2^r)
          (fresh_gate prior legal h (by have := d.isLt; omega)).2
      obtain ⟨a,oa,ha,ha'⟩ := split i left
      have compatible : ∃ b : Fin (j.val+1), b.val ≤ j.val-b.val ∧
          2^r-b.val ∈ old ∧ 2^r-(j.val-b.val) ∈ old ∧ (i = j → a.val = b.val) := by
        by_cases eq : i = j
        · subst j; exact ⟨a,oa,ha,ha',fun _ => rfl⟩
        · obtain ⟨b,ob,hb,hb'⟩ := split j right
          exact ⟨b,ob,hb,hb',fun h => (eq h).elim⟩
      obtain ⟨b,ob,hb,hb',coherent⟩ := compatible
      have cert := closed s i j pos a b oa ob coherent
      simp only [supports,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cert
      obtain ⟨x,hx,y,hy,positive,strong⟩ := cert
      have retained (v : Nat) (h : v ∈ [a.val,i.val-a.val,b.val,j.val-b.val]) :
          v < 34 ∧ 2^r-v ∈ old := by
        have := a.isLt; have := b.isLt; have := i.isLt; have := j.isLt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h|h|h|h <;> subst v <;> exact ⟨by omega,by assumption⟩
      obtain ⟨lx,mx⟩ := retained x hx
      obtain ⟨ly,my⟩ := retained y hy
      have lower := ih hr ⟨x,lx⟩ ⟨y,ly⟩ positive mx my
      change pairCredit s x y + 2*(r-6) ≤ w at lower
      have fi := (fresh_gate prior legal left (by have := i.isLt; omega)).1
      have fj := (fresh_gate prior legal right (by have := j.isLt; omega)).1
      have paid : gatesNeeded i j ≤ batch.length := by
        unfold gatesNeeded
        split
        · exact List.length_pos_of_mem fi
        · exact distinct_cost fi fj (by have := i.isLt; have := j.isLt; rw [Nat.pow_succ]; omega)
      omega

theorem single_lower (run : Run s width k work stock) (hk : 7 ≤ k) (d : Fin 34) (pos : 0 < d.val)
    (hit : 2^k-d.val ∈ stock) : atSeven s d + 2*(k-7) ≤ work := by
  cases run with
  | start => omega
  | @step r w old prior batch legal fits =>
    have cap : 64 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ r)
    have range := d.isLt
    obtain ⟨new,gate⟩ := fresh_gate prior legal hit (by omega)
    obtain ⟨a,oa,ha,hb⟩ := deficit_parents prior (by omega : d.val < 2^r) gate
    obtain ⟨positive,credit⟩ := last_split s d pos a oa
    have la := a.isLt
    have bound := pair_lower prior (by omega) ⟨a.val,by omega⟩ ⟨d.val-a.val,by omega⟩ positive ha hb
    change pairCredit s a.val (d.val-a.val) + 2*(r-6) ≤ w at bound
    have paid := List.length_pos_of_mem new
    omega

end Chains.Stability

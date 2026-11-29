import Chains.JointBase
import Chains.Deficit

namespace Chains.Joint

private theorem fresh (prior : Run s width r w stock) (legal : ∀ v ∈ batch, Gate s stock v)
    (mem : value ∈ batch ++ stock) (high : 2^r < value) : value ∈ batch ∧ Gate s stock value := by
  have hit := (List.mem_append.mp mem).resolve_right (fun h => (Nat.not_lt_of_ge (bounds prior h).2) high)
  exact ⟨hit,legal _ hit⟩

private theorem parents (prior : Run s width r w stock) (cap : 32 ≤ 2^r) (d : Fin 22)
    (gate : Gate s stock (2^(r+1)-d.val)) :
    ∃ part : Fin (d.val+1), part.val ≤ d.val-part.val ∧
      2^r-part.val ∈ stock ∧ 2^r-(d.val-part.val) ∈ stock := by
  rw [Nat.pow_succ] at gate
  have lim := d.isLt
  obtain ⟨left,hl,right,hr,sum⟩ := high_parents prior (by omega) gate
  have bl := (bounds prior hl).2
  have br := (bounds prior hr).2
  by_cases order : right ≤ left
  · refine ⟨⟨2^r-left,by omega⟩,by dsimp; omega,?_,?_⟩
    · simpa only [show 2^r-(2^r-left) = left by omega] using hl
    · simpa only [show 2^r-(d.val-(2^r-left)) = right by omega] using hr
  · refine ⟨⟨2^r-right,by omega⟩,by dsimp; omega,?_,?_⟩
    · simpa only [show 2^r-(2^r-right) = right by omega] using hr
    · simpa only [show 2^r-(d.val-(2^r-right)) = left by omega] using hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem closure (s : Bool) (i j : Fin 22) (positive : 0 < pairCost s i j)
    (a : Fin (i.val+1)) (b : Fin (j.val+1)) (oa : a.val ≤ i.val-a.val) (ob : b.val ≤ j.val-b.val) :
    let inputs := [a.val,i.val-a.val,b.val,j.val-b.val]
    inputs.any fun x => inputs.any fun y => pairCost s i j ≤ pairCost s x y := by
  revert s i j
  decide +kernel

theorem pair_lower (run : Run s width k work stock) (hk : 6 ≤ k) (i j : Fin 22)
    (positive : 0 < pairCost s i j) (left : 2^k-i.val ∈ stock) (right : 2^k-j.val ∈ stock) :
    pairCost s i j + 2*(k-6) ≤ work := by
  induction run generalizing i j with
  | start => omega
  | @step r w old prior batch legal fits ih =>
    have cap : 32 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ r)
    have limitI := i.isLt
    have limitJ := j.isLt
    have two := Nat.pow_succ 2 r
    have order : i.val < j.val := by
      apply Classical.byContradiction
      intro h
      simp [pairCost, Nat.le_of_not_gt h] at positive
    have fl := fresh prior legal left (by omega)
    have fr := fresh prior legal right (by omega)
    have used := distinct_cost fl.1 fr.1 (by omega)
    by_cases base : r = 5
    · subst r
      have bound := (five prior i j fl.2 fr.2).2
      omega
    · obtain ⟨a,oa,ha,ha'⟩ := parents prior cap i fl.2
      obtain ⟨b,ob,hb,hb'⟩ := parents prior cap j fr.2
      have cert := closure s i j positive a b oa ob
      dsimp only at cert
      simp only [List.any_eq_true,decide_eq_true_eq] at cert
      obtain ⟨x,hx,y,hy,strong⟩ := cert
      have retained (v : Nat) (h : v ∈ [a.val,i.val-a.val,b.val,j.val-b.val]) :
          v < 22 ∧ 2^r-v ∈ old := by
        have := a.isLt
        have := b.isLt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h|h|h|h <;> subst v <;> exact ⟨by omega,by assumption⟩
      obtain ⟨bx,mx⟩ := retained x hx
      obtain ⟨by_,my⟩ := retained y hy
      have lower := ih (by omega) ⟨x,bx⟩ ⟨y,by_⟩ (by exact Nat.lt_of_lt_of_le positive strong) mx my
      change pairCost s x y + 2*(r-6) ≤ w at lower
      omega

private def wanted (s : Bool) (d : Nat) := d = 17 ∨ (s = true ∧ d ∈ thirdDeficits)

private def atSeven (s : Bool) (d : Nat) : Nat :=
  if d = 17 then (if s then 9 else 11) else 10

private theorem final_split (s : Bool) (d : Fin 22) (hd : wanted s d) (a : Fin (d.val+1))
    (order : a.val ≤ d.val-a.val) :
    if a.val = d.val-a.val then (a.val = 2 ∨ a.val = 3 ∨ a.val = 5) ∧ atSeven s d ≤ 10
    else atSeven s d ≤ pairCost s a.val (d.val-a.val)+1 := by
  revert s d
  unfold wanted
  decide +kernel

theorem six_single (run : Run s width 6 work stock) (d : Fin 22) (hit : 64-d.val ∈ stock) :
    singleCost s d ≤ work := by
  cases run with
  | @step _ w old prior batch legal fits =>
    have limit := d.isLt
    have fl := fresh prior legal hit (by change 32 < 64-d.val; omega)
    have bound := (five prior d d fl.2 fl.2).1
    have used := List.length_pos_of_mem fl.1
    omega

theorem from_seven (run : Run s width k work stock) (hk : 7 ≤ k) (d : Fin 22)
    (hd : d.val = 17 ∨ (s = true ∧ d.val ∈ thirdDeficits)) (hit : 2^k-d.val ∈ stock) :
    (if d.val = 17 then (if s then 9 else 11) else 10) + 2*(k-7) ≤ work := by
  change atSeven s d + 2*(k-7) ≤ work
  cases run with
  | start => omega
  | @step r w old prior batch legal fits =>
    have cap : 64 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ r)
    have limit := d.isLt
    have two := Nat.pow_succ 2 r
    have fl := fresh prior legal hit (by omega)
    have used := List.length_pos_of_mem fl.1
    obtain ⟨a,order,ha,hb⟩ := parents prior (by omega) d fl.2
    have cert := final_split s d hd a order
    split at cert
    · obtain ⟨vals,goal⟩ := cert
      have bound := deficit_lower prior (by omega) ha (deficit := a.val) (by omega) (by omega) (by omega)
      rcases vals with h|h|h <;> rw [h] at bound <;> simp [allowance] at bound <;> omega
    · have positive : 0 < pairCost s a.val (d.val-a.val) := by
        have low : 9 ≤ atSeven s d := by unfold atSeven; split <;> cases s <;> decide
        omega
      have range := a.isLt
      have bound := pair_lower prior (by omega) ⟨a.val,by omega⟩ ⟨d.val-a.val,by omega⟩ positive ha hb
      change pairCost s a.val (d.val-a.val) + 2*(r-6) ≤ w at bound
      omega

end Chains.Joint

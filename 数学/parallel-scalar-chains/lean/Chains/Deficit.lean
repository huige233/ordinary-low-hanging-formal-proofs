import Chains.Small

namespace Chains

def allowance (signed : Bool) : Nat → Nat
  | 1 => 1
  | 2 | 3 | 5 => 2
  | 4 | 6 | 7 => 3
  | 8 => 4
  | 9 => if signed then 3 else 2
  | _ => 0

private theorem base_pair (s : Bool) (i j : Fin 10) (pos : 0 < i.val+j.val)
    (hi : i.val+j.val ≤ 9) :
    10 ≤ Small.bound s 4 (16-i.val) (16-j.val) + allowance s (i.val+j.val) + 2 := by
  revert s i j
  decide +kernel

private theorem split_credit (s : Bool) (i j : Fin 10) (pos : 0 < i.val+j.val)
    (hi : i.val+j.val ≤ 9) :
    let bonus := if i = j then 1 else 0
    (0 < i.val ∧ allowance s i.val + bonus ≤ allowance s (i.val+j.val)) ∨
    (0 < j.val ∧ allowance s j.val + bonus ≤ allowance s (i.val+j.val)) := by
  revert s i j
  decide +kernel

private theorem before (run : Run signed width depth work stock) (hd : 4 ≤ depth)
    (gate : Gate signed stock value) (eq : value + deficit = 2^(depth+1))
    (pos : 0 < deficit) (small : deficit ≤ 9) :
    2*(depth+1) ≤ work + allowance signed deficit + 2 := by
  induction run generalizing value deficit with
  | start => omega
  | @step r cost prev prior batch legal fits ih =>
    let cap := 2^(r+1)
    have hc : 16 ≤ cap := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    change value + deficit = 2^(r+1+1) at eq
    rw [Nat.pow_succ] at eq
    change value + deficit = cap * 2 at eq
    have trace := Run.step prior batch legal fits
    obtain ⟨left, hl, right, hr, heq⟩ := high_parents trace (by change cap < value; omega) gate
    have bl : left ≤ cap := (bounds trace hl).2
    have br : right ≤ cap := (bounds trace hr).2
    let i : Fin 10 := ⟨cap-left, by omega⟩
    let j : Fin 10 := ⟨cap-right, by omega⟩
    have sum : i.val + j.val = deficit := by dsimp [i,j]; omega
    by_cases base : r+1 = 4
    · have bound := Small.small_bound trace (by omega) hl hr
      rw [base] at bound
      have cv : cap = 16 := by simp [cap,base]
      have el : 16-i.val = left := by dsimp [i]; omega
      have er : 16-j.val = right := by dsimp [j]; omega
      have cert := base_pair signed i j (by omega) (by omega)
      rw [sum,el,er] at cert
      omega
    · have prevCap : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ r)
      have double : cap = 2^r * 2 := Nat.pow_succ ..
      have fresh {v : Nat} (hv : v ∈ batch ++ prev) (large : 2^r < v) : v ∈ batch := by
        rcases List.mem_append.mp hv with yes | old
        · exact yes
        · have := (bounds prior old).2; omega
      have fl := fresh hl (by omega)
      have fr := fresh hr (by omega)
      have used : 2 ≤ batch.length + (if i = j then 1 else 0) := by
        split
        · cases batch <;> simp_all
        · have := distinct_cost fl fr (by intro same; apply ‹i ≠ j›; apply Fin.ext; simp [i,j,same])
          omega
      have credit := split_credit signed i j (by omega) (by omega)
      dsimp only at credit
      rw [sum] at credit
      rcases credit with ⟨positive,weight⟩ | ⟨positive,weight⟩
      · have prevBound := ih (by omega) (legal _ fl) (deficit := i.val)
            (by change left + (cap-left) = cap; omega) positive (by omega)
        omega
      · have prevBound := ih (by omega) (legal _ fr) (deficit := j.val)
            (by change right + (cap-right) = cap; omega) positive (by omega)
        omega

theorem deficit_lower (run : Run signed width depth work stock) (hd : 5 ≤ depth)
    (mem : target ∈ stock) (eq : target + deficit = 2^depth)
    (pos : 0 < deficit) (small : deficit ≤ 9) :
    2*depth ≤ work + allowance signed deficit + 1 := by
  cases run with
  | start => omega
  | @step r cost prev prior batch legal _ =>
    have cap : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ r)
    rcases List.mem_append.mp mem with fresh | old
    · have bound := before prior (by omega) (legal _ fresh) eq pos small
      cases batch <;> simp_all <;> omega
    · have := (bounds prior old).2
      rw [Nat.pow_succ] at eq
      omega

end Chains

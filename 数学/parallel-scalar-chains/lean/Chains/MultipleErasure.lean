import Chains.Erasure

namespace Chains.Erasure

def Guarantees (signed : Bool) (target : Nat) : Nat → Nat → Nat → List Nat → Prop
  | 0, _, _, stock => target ∈ stock
  | rounds+1, losses, budget, stock =>
    ∃ batch : List Nat, batch.length ≤ budget ∧
      (∀ value ∈ batch, Gate signed stock value) ∧
      ∀ (lost kept : List Nat), (lost ++ kept).Perm batch → lost.length ≤ losses →
        Guarantees signed target rounds (losses-lost.length) (budget-batch.length) (kept++stock)

private def Bounded (level : Nat) (stock : List Nat) :=
  ∀ value ∈ stock, 0 < value ∧ value ≤ 2^level

private theorem output_bound (bounded : Bounded level stock) (gate : Gate signed stock value) :
    0 < value ∧ value ≤ 2^(level+1) := by
  rw [Nat.pow_succ]
  cases gate with
  | add hl hr => have := bounded _ hl; have := bounded _ hr; omega
  | sub _ hl hr lt => have := bounded _ hl; have := bounded _ hr; omega

private theorem advance_bound (bounded : Bounded level stock)
    (legal : ∀ value ∈ batch, Gate signed stock value)
    (split : (lost++kept).Perm batch) : Bounded (level+1) (kept++stock) := by
  intro value mem
  rcases List.mem_append.mp mem with fresh|old
  · exact output_bound bounded (legal _ (split.mem_iff.mp (List.mem_append_right _ fresh)))
  · have := bounded _ old; rw [Nat.pow_succ]; omega

private theorem parents (pos : 1 ≤ level) (bounded : Bounded level stock)
    (gate : Gate signed stock (2^(level+1)-1)) : 2^level ∈ stock ∧ 2^level-1 ∈ stock := by
  have cap : 2 ≤ 2^level := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  generalize equation : 2^(level+1)-1 = value at gate
  rw [Nat.pow_succ] at equation
  cases gate with
  | @add left right hl hr =>
    have := bounded _ hl; have := bounded _ hr
    have cases : (left = 2^level ∧ right = 2^level-1) ∨ (right = 2^level ∧ left = 2^level-1) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  | sub _ hl _ _ => have := bounded _ hl; omega

private theorem needs_pair (pos : 1 ≤ level) (bounded : Bounded level stock)
    (ok : Guarantees signed (2^(level+(remaining+1))-1) (remaining+1) losses budget stock) :
    2^level ∈ stock ∧ 2^level-1 ∈ stock := by
  induction remaining generalizing level losses budget stock with
  | zero =>
    obtain ⟨batch,_,legal,respond⟩ := ok
    have mem : 2^(level+1)-1 ∈ batch++stock := respond [] batch (by simp) (by simp)
    rcases List.mem_append.mp mem with new|old
    · exact parents pos bounded (legal _ new)
    · have small := bounded _ old
      have : 2 ≤ 2^level := Nat.pow_le_pow_right (by decide : 0 < 2) pos
      rw [Nat.pow_succ] at small
      omega
  | succ remaining ih =>
    obtain ⟨batch,_,legal,respond⟩ := ok
    have next := respond [] batch (by simp) (by simp)
    have bnd := advance_bound bounded legal (lost := []) (kept := batch) (by simp)
    rw [show level+(remaining+1+1) = (level+1)+(remaining+1) by omega] at next
    have near := (ih (by omega) bnd next).2
    rcases List.mem_append.mp near with new|old
    · exact parents pos bounded (legal _ new)
    · have small := bounded _ old
      have : 2 ≤ 2^level := Nat.pow_le_pow_right (by decide : 0 < 2) pos
      rw [Nat.pow_succ] at small
      omega

private theorem copies_needed {batch : List Nat} (safe : ∀ (lost kept : List Nat),
    (lost++kept).Perm batch → lost.length ≤ losses → value ∈ kept) :
    losses+1 ≤ batch.count value := by
  apply Classical.byContradiction
  intro short
  let lost := batch.filter (· == value)
  let kept := batch.filter fun x => !(x == value)
  have affordable : lost.length ≤ losses := by
    change (batch.filter (· == value)).length ≤ losses
    rw [← List.count_eq_length_filter]; omega
  have hit := safe lost kept (List.filter_append_perm _ _) affordable
  simp [kept] at hit

private theorem two_counts {batch : List Nat} (different : first ≠ second) :
    batch.count first + batch.count second ≤ batch.length := by
  induction batch with
  | nil => simp
  | cons head rest ih =>
    by_cases one : head = first <;> by_cases two : head = second <;>
      simp_all <;> omega

private theorem repeat_survives {lost kept batch : List Nat}
    (split : (lost++kept).Perm batch) (limit : lost.length ≤ losses)
    (many : losses+1 ≤ batch.count value) : value ∈ kept := by
  have count := split.count_eq value
  rw [List.count_append] at count
  have bound : lost.count value ≤ lost.length := List.count_le_length
  apply Classical.byContradiction
  intro absent
  rw [List.count_eq_zero.mpr absent] at count
  omega

private def tailWork (losses extra : Nat) := (losses+1)*(2*extra+1)

private theorem tail_lower (pos : 1 ≤ level) (bounded : Bounded level stock)
    (ok : Guarantees signed (2^(level+(extra+1))-1) (extra+1) losses budget stock) :
    tailWork losses extra ≤ budget := by
  induction extra generalizing level budget stock with
  | zero =>
    obtain ⟨batch,paid,_,respond⟩ := ok
    have many := copies_needed (value := 2^(level+1)-1) (fun lost kept split limit => by
      have hit : 2^(level+1)-1 ∈ kept++stock := respond lost kept split limit
      rcases List.mem_append.mp hit with new|old
      · exact new
      · have small := bounded _ old
        have : 2 ≤ 2^level := Nat.pow_le_pow_right (by decide : 0 < 2) pos
        rw [Nat.pow_succ] at small
        omega)
    have size : batch.count (2^(level+1)-1) ≤ batch.length := List.count_le_length
    simpa [tailWork] using (Nat.le_trans many (Nat.le_trans size paid))
  | succ extra ih =>
    obtain ⟨batch,paid,legal,respond⟩ := ok
    rw [show level+(extra+1+1) = (level+1)+(extra+1) by omega] at respond
    have fresh (value : Nat) (large : 2^level < value) {kept : List Nat}
        (mem : value ∈ kept++stock) : value ∈ kept := by
      rcases List.mem_append.mp mem with new|old
      · exact new
      · have := bounded _ old; omega
    have cap : 2 ≤ 2^level := Nat.pow_le_pow_right (by decide : 0 < 2) pos
    have needed (lost kept : List Nat) (split : (lost++kept).Perm batch) (limit : lost.length ≤ losses) :=
      needs_pair (by omega : 1 ≤ level+1) (advance_bound bounded legal split)
        (respond lost kept split limit)
    have top := copies_needed (value := 2^(level+1)) (fun lost kept split limit =>
      fresh _ (by rw [Nat.pow_succ]; omega) (needed lost kept split limit).1)
    have near := copies_needed (value := 2^(level+1)-1) (fun lost kept split limit =>
      fresh _ (by rw [Nat.pow_succ]; omega) (needed lost kept split limit).2)
    have count := two_counts (batch := batch) (first := 2^(level+1)) (second := 2^(level+1)-1)
      (by rw [Nat.pow_succ]; omega)
    have next := respond [] batch (by simp) (by simp)
    have remain := ih (by omega : 1 ≤ level+1) (advance_bound bounded legal (lost := []) (by simp)) next
    unfold tailWork at *
    rw [show 2*(extra+1)+1 = (2*extra+1)+2 by omega,Nat.mul_add,Nat.mul_two]
    omega

private theorem tail_upper (pos : 1 ≤ level) (top : 2^level ∈ stock)
    (near : 2^level-1 ∈ stock) (remaining : losses ≤ capacity) :
    Guarantees signed (2^(level+(extra+1))-1) (extra+1) losses (tailWork capacity extra) stock := by
  have doubling {r : Nat} {old : List Nat} (mem : 2^r ∈ old) : Gate signed old (2^(r+1)) := by
    rw [Nat.pow_succ,Nat.mul_two]; exact .add mem mem
  have adjacent {r : Nat} {old : List Nat} (hi : 2^r ∈ old) (lo : 2^r-1 ∈ old) :
      Gate signed old (2^(r+1)-1) := by
    have := Nat.two_pow_pos r
    rw [show 2^(r+1)-1 = 2^r+(2^r-1) by rw [Nat.pow_succ]; omega]
    exact .add hi lo
  induction extra generalizing level stock losses with
  | zero =>
    let batch := List.replicate (capacity+1) (2^(level+1)-1)
    refine ⟨batch,by simp [batch,tailWork],?_,?_⟩
    · intro value mem; rw [List.eq_of_mem_replicate mem]; exact adjacent top near
    · intro lost kept split limit
      exact List.mem_append_left _ (repeat_survives split limit (by simp [batch]; omega))
  | succ extra ih =>
    let batch := List.replicate (capacity+1) (2^(level+1)) ++ List.replicate (capacity+1) (2^(level+1)-1)
    have length : batch.length = 2*(capacity+1) := by simp [batch]; omega
    have cost : tailWork capacity (extra+1) = tailWork capacity extra+2*(capacity+1) := by
      unfold tailWork
      rw [show 2*(extra+1)+1 = (2*extra+1)+2 by omega,Nat.mul_add,Nat.mul_comm (capacity+1) 2]
    refine ⟨batch,by rw [length,cost]; omega,?_,?_⟩
    · intro value mem
      rcases List.mem_append.mp mem with one|two
      · rw [List.eq_of_mem_replicate one]; exact doubling top
      · rw [List.eq_of_mem_replicate two]; exact adjacent top near
    · intro lost kept split limit
      have nextTop : 2^(level+1) ∈ kept := repeat_survives split limit (by
        simp only [batch,List.count_append,List.count_replicate_self]; omega)
      have nextNear : 2^(level+1)-1 ∈ kept := repeat_survives split limit (by
        simp only [batch,List.count_append,List.count_replicate_self]; omega)
      rw [cost,length,Nat.add_sub_cancel,show level+(extra+1+1) = level+1+(extra+1) by omega]
      exact ih (by omega) (List.mem_append_left stock nextTop) (List.mem_append_left stock nextNear)
        (by omega)

theorem mersenne_fault_budget (signed : Bool) (losses extra : Nat) :
    let depth := extra+2
    let optimum := (losses+1)*(2*depth-2)
    Guarantees signed (2^depth-1) depth losses optimum [1] ∧
      ∀ budget, Guarantees signed (2^depth-1) depth losses budget [1] → optimum ≤ budget := by
  dsimp only
  let batch := List.replicate (losses+1) 2
  have cost : (losses+1)*(2*(extra+2)-2) = tailWork losses extra+(losses+1) := by
    unfold tailWork
    rw [show 2*(extra+2)-2 = (2*extra+1)+1 by omega,Nat.mul_succ]
  have legal : ∀ value ∈ batch, Gate signed [1] value := by
    intro value mem; rw [List.eq_of_mem_replicate mem]
    exact Gate.add (left := 1) (right := 1) (by simp) (by simp)
  have bounded : Bounded 0 [1] := by intro value mem; simp_all
  have clock : extra+2 = 1+(extra+1) := by omega
  constructor
  · refine ⟨batch,by rw [cost]; simp [batch],legal,?_⟩
    intro lost kept split limit
    have hit : 2 ∈ kept := repeat_survives split limit (by simp [batch])
    rw [cost,show batch.length = losses+1 by simp [batch],Nat.add_sub_cancel,clock]
    exact tail_upper (level := 1) (by decide) (by simpa using List.mem_append_left [1] hit)
      (by simp) (Nat.sub_le ..)
  · intro budget ok
    obtain ⟨first,paid,firstLegal,respond⟩ := ok
    rw [clock] at respond
    have many := copies_needed (value := 2) (fun lost kept split limit => by
      have := (needs_pair (by decide : 1 ≤ 1) (advance_bound bounded firstLegal split)
        (respond lost kept split limit)).1
      simpa using this)
    have size : first.count 2 ≤ first.length := List.count_le_length
    have remain := tail_lower (by decide : 1 ≤ 1) (advance_bound bounded firstLegal (lost := []) (by simp))
      (respond [] first (by simp) (by simp))
    simp only [List.length_nil,Nat.sub_zero] at remain
    rw [cost]; omega

end Chains.Erasure

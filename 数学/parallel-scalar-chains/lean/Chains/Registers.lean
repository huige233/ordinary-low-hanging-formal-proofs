import Chains.Model

namespace Chains.Registers

inductive Live (signed : Bool) (registers : Nat) : Nat → Nat → List Nat → Prop where
  | start : Live signed registers 0 0 []
  | step (prior : Live signed registers depth work old) (batch saved : List Nat)
      (gates : ∀ value ∈ batch, Gate signed (1 :: old) value) (width : batch.length ≤ 2)
      (storage : saved.length ≤ registers) (available : ∀ value ∈ saved, value ∈ batch ++ old) :
      Live signed registers (depth+1) (work+batch.length) saved

private theorem live_cap (run : Live signed registers level paid stock) (mem : value ∈ 1::stock) :
    value ≤ 2^level := by
  induction run generalizing value with
  | start => simp_all
  | @step level paid old prior batch saved legal _ _ available ih =>
    rcases List.mem_cons.mp mem with rfl|stored
    · exact Nat.two_pow_pos _
    · rcases List.mem_append.mp (available _ stored) with fresh|kept
      · rw [Nat.pow_succ]
        cases legal _ fresh with
        | add hl hr => have := ih hl; have := ih hr; omega
        | sub _ hl _ _ => have := ih hl; omega
      · have := ih (List.mem_cons_of_mem 1 kept)
        rw [Nat.pow_succ]; omega

theorem one_register_odd (run : Live signed 1 (level+1) paid saved)
    (hit : value ∈ saved) (odd : value%2 = 1) : value ≤ 2^level+1 := by
  cases run with
  | @step _ _ old prior batch _ legal _ _ available =>
    have small : old.length ≤ 1 := by cases prior <;> simp_all
    rcases List.mem_append.mp (available _ hit) with fresh|kept
    · cases legal _ fresh with
      | @add left right hl hr =>
        have upperLeft := live_cap prior hl
        have upperRight := live_cap prior hr
        rcases List.mem_cons.mp hl with one|holdLeft
        · omega
        · rcases List.mem_cons.mp hr with one|holdRight
          · omega
          · by_cases same : left = right
            · omega
            · have := distinct_cost holdLeft holdRight same; omega
      | sub _ hl _ _ => have := live_cap prior hl; omega
    · have := live_cap prior (List.mem_cons_of_mem 1 kept); omega

theorem family_one (ht : 1 ≤ t) (run : Live signed 1 (t+6) paid saved) :
    37*2^t+3 ∉ saved := by
  intro hit
  obtain ⟨index,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have odd : (37*2^(index+1)+3)%2 = 1 := by rw [Nat.pow_succ]; omega
  have high := one_register_odd (level := index+1+5) run hit odd
  rw [Nat.pow_add 2 (index+1) 5] at high
  omega

theorem parent_cutoff {left right cap : Nat} (hl : left ≤ cap) (hr : right ≤ cap)
    (high : 74*cap < 64*(left+right)) : 10*cap < 64*left ∧ 10*cap < 64*right := by omega

private theorem powers (s : Bool) (capacity : 1 ≤ registers) (depth : Nat) :
    Live s registers (depth+1) (depth+1) [2^(depth+1)] := by
  induction depth with
  | zero =>
    exact .step .start [2] [2] (by simpa using
      (Gate.add (signed := s) (left := 1) (right := 1) (by simp) (by simp))) (by decide) capacity (by simp)
  | succ depth ih =>
    let current := 2^(depth+1)
    have gate : Gate s [1,current] (current+current) := .add (by simp) (by simp)
    have run := Live.step ih [current+current] [current+current] (by simpa using gate)
      (by simp) capacity (by simp)
    simpa [current,Nat.pow_succ,Nat.mul_two] using run

private theorem with_three (s : Bool) (extra : Nat) :
    Live s 2 (2+extra) (3+extra) [2^(2+extra),3] := by
  induction extra with
  | zero =>
    have prior := powers s (registers := 2) (by decide) 0
    apply Live.step prior [4,3] [4,3] _ (by decide) (by decide) (by simp)
    intro value mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .add (left := 2) (right := 2) (by decide) (by decide)
    · have eq : value = 3 := by simpa using mem
      exact eq ▸ Gate.add (left := 2) (right := 1) (by decide) (by decide)
  | succ extra ih =>
    let current := 2^(2+extra)
    have gate : Gate s [1,current,3] (current+current) := .add (by simp) (by simp)
    have run := Live.step ih [current+current] [current+current,3] (by simpa using gate)
      (by simp) (by simp) (by simp)
    change Live s 2 (2+extra+1) (3+extra+1) [2^(2+extra+1),3]
    simpa only [current,Nat.pow_succ,Nat.mul_two,List.length_cons,List.length_nil] using run

private def readReg (stock : List Nat) (index : Nat) := (1::stock)[index]?.getD 1

private theorem read_mem : readReg stock index ∈ 1::stock := by
  unfold readReg
  cases h : (1::stock)[index]? with
  | none => simp
  | some value => exact List.mem_of_getElem? h

private structure Instruction where
  gates : List (Nat × Nat)
  retain : List Nat

private def batch (inst : Instruction) (old : List Nat) :=
  inst.gates.map fun (left,right) => readReg old left + readReg old right

private def keep (inst : Instruction) (old : List Nat) :=
  inst.retain.filterMap fun index => (batch inst old ++ old)[index]?

private def perform (old : List Nat) : List Instruction → List Nat
  | [] => old
  | inst :: rest => perform (keep inst old) rest

private def work (plan : List Instruction) := (plan.map fun inst => inst.gates.length).sum

private theorem sound (run : Live s registers depth paid old)
    (fits : ∀ inst ∈ plan, inst.gates.length ≤ 2 ∧ inst.retain.length ≤ registers) :
    Live s registers (depth+plan.length) (paid+work plan) (perform old plan) := by
  induction plan generalizing depth paid old with
  | nil => simpa [perform,work] using run
  | cons inst rest ih =>
    obtain ⟨width,storage⟩ := fits inst (by simp)
    have legal : ∀ value ∈ batch inst old, Gate s (1::old) value := by
      intro value mem
      obtain ⟨⟨left,right⟩,_,rfl⟩ := List.mem_map.mp mem
      exact .add read_mem read_mem
    have save : (keep inst old).length ≤ registers := Nat.le_trans (List.length_filterMap_le _ _) storage
    have avail : ∀ value ∈ keep inst old, value ∈ batch inst old ++ old := by
      intro value mem
      obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp mem
      exact List.mem_of_getElem? hit
    have next := run.step (batch inst old) (keep inst old) legal (by simpa [batch] using width) save avail
    have later := ih next (fun op mem => fits op (by simp [mem]))
    simpa [perform,work,batch,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later

private def threePlan : List Instruction := [
  ⟨[(1,1)],[0,1]⟩, ⟨[(1,1)],[0,2]⟩, ⟨[(1,1),(1,0)],[0,1,3]⟩,
  ⟨[(1,2)],[0,3]⟩, ⟨[(1,1),(1,2)],[0,1]⟩, ⟨[(1,2)],[0]⟩]

private def twoPlan : List Instruction := [
  ⟨[(1,1),(1,2)],[0,1]⟩, ⟨[(1,1)],[0,2]⟩, ⟨[(1,1),(1,2)],[0,1]⟩,
  ⟨[(1,1)],[0,2]⟩, ⟨[(1,1)],[0,2]⟩, ⟨[(1,2)],[0]⟩]

theorem family_three (s : Bool) (ht : 1 ≤ t) :
    Live s 3 (t+6) (t+8) [37*2^t+3] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  have prior := powers s (registers := 3) (by decide) r
  rw [Nat.add_comm r 1] at prior
  have result := sound (plan := threePlan) prior (by decide)
  have output (value : Nat) : perform [value] threePlan = [37*value+3] := by
    change [_] = [_]
    congr 1
    simp +decide [keep,batch,readReg]
    omega
  simpa only [output,show threePlan.length = 6 by rfl,show work threePlan = 8 by rfl] using result

theorem family_two (s : Bool) (ht : 2 ≤ t) :
    Live s 2 (t+6) (t+9) [37*2^t+3] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  have result := sound (plan := twoPlan) (with_three s r) (by decide)
  have output (value : Nat) : perform [value,3] twoPlan = [37*value+3] := by
    change [_] = [_]
    congr 1
    simp +decide [keep,batch,readReg]
    omega
  simpa only [output,show twoPlan.length = 6 by rfl,show work twoPlan = 8 by rfl,
    show 3+r+8 = 2+r+9 by omega] using result

end Chains.Registers

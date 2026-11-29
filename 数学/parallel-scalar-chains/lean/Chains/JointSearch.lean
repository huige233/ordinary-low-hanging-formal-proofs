import Chains.Upper

namespace Chains.Joint

def pairCost (signed : Bool) (i j : Nat) : Nat :=
  if i ≥ j then 0 else if signed then
    if i+j ≤ 21 ∧ (i ≠ 0 ∨ j ∉ [8,12,14,15,16,17,18,20]) then 9
    else if i+j ≤ 17 ∧ (i ≠ 0 ∨ j ≠ 16) then 8 else 0
  else if i+j ≤ 17 ∧ (i ≠ 0 ∨ j ∈ [1,2,3,5,9,17]) ∧ (i ≠ 4 ∨ j ∉ [8,12]) then 10
  else 0

def singleCost (signed : Bool) (d : Nat) : Nat :=
  if d = 17 then (if signed then 7 else 8) else if signed && d ∈ thirdDeficits then 8 else 0

private def bits : List Nat → Nat
  | [] => 0
  | head :: tail => 2^head ||| bits tail

private theorem bit_mem (h : value ∈ stock) : (bits stock).testBit value := by
  induction stock with
  | nil => simp at h
  | cons head tail ih =>
    rcases List.mem_cons.mp h with eq|mem
    · simp [bits,eq]
    · simp [bits,ih mem]

private def shifts (signed : Bool) (mask : Nat) : List Nat → Nat
  | [] => 0
  | head :: tail => (mask <<< head) ||| (if signed then mask >>> head else 0) ||| shifts signed mask tail

private theorem shift_mem (mem : offset ∈ stock)
    (h : (mask <<< offset).testBit value = true ∨
      (s = true ∧ (mask >>> offset).testBit value = true)) :
    (shifts s mask stock).testBit value := by
  induction stock with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst offset
      rcases h with h|⟨on,h⟩ <;> simp_all [shifts]
    · simp [shifts,ih rest]

private def outputs (s : Bool) (stock : List Nat) := shifts s (bits stock) stock

private theorem recorded (sub : ∀ v ∈ stock, v ∈ available) (gate : Gate s stock value) :
    (outputs s available).testBit value := by
  cases gate with
  | add ha hb =>
    apply shift_mem (sub _ hb) (Or.inl ?_)
    simp [Nat.testBit_shiftLeft,bit_mem (sub _ ha)]
  | @sub left right on ha hb lt =>
    apply shift_mem (sub _ hb) (Or.inr ⟨on,?_⟩)
    simpa only [Nat.testBit_shiftRight,show right+(left-right) = left by omega,
      show left-right+right = left by omega] using bit_mem (sub _ ha)

private def batches : List Nat → Nat → List (List Nat)
  | [], _ | _ :: _, 0 => [[]]
  | head :: tail, remaining+1 =>
    batches tail (remaining+1) ++ (batches tail remaining).map (head :: ·)

private theorem covered (choices raw : List Nat) (limit : Nat) (le : raw.length ≤ limit) :
    ∃ take ∈ batches choices limit, take.length ≤ raw.length ∧
      ∀ v ∈ raw, v ∈ choices → v ∈ take := by
  induction choices generalizing raw limit with
  | nil => exact ⟨[],by cases limit <;> simp [batches],by simp,by simp⟩
  | cons head tail ih =>
    cases limit with
    | zero => have empty : raw = [] := List.length_eq_zero_iff.mp (by omega); subst raw; simp [batches]
    | succ lim =>
      by_cases present : head ∈ raw
      · have small := List.length_erase_of_mem present
        obtain ⟨part,mem,size,includes⟩ := ih (raw.erase head) lim (by omega)
        refine ⟨head::part,List.mem_append_right _ (List.mem_map.mpr ⟨part,mem,rfl⟩),?_,?_⟩
        · have : 0 < raw.length := List.length_pos_of_mem present
          simp; omega
        · intro v hv hc
          by_cases eq : v = head
          · simp [eq]
          · exact List.mem_cons_of_mem _ (includes _ ((List.mem_erase_of_ne eq).mpr hv)
              ((List.mem_cons.mp hc).resolve_left eq))
      · obtain ⟨part,mem,size,includes⟩ := ih raw (lim+1) le
        exact ⟨part,List.mem_append_left _ mem,size,fun v hv hc =>
          includes v hv ((List.mem_cons.mp hc).resolve_left (by rintro rfl; exact present hv))⟩

def extensions (s : Bool) (r : Nat) (entry : Nat × List Nat) : List (Nat × List Nat) :=
    let (cost, stock) := entry
    let possible := outputs s stock
    let choices := ((List.range (2^(r+1))).map (·+1)).filter fun v =>
      possible.testBit v && !(stock.contains v)
    (batches choices (7-cost)).map fun batch => (cost+batch.length,batch++stock)

private def prefixes (s : Bool) : Nat → List (Nat × List Nat)
  | 0 => [(0,[1])]
  | r+1 => (prefixes s r).flatMap (extensions s r)

private theorem prefix_covers (run : Run s width r work stock) (small : work ≤ 7) :
    ∃ cost available, (cost,available) ∈ prefixes s r ∧ cost ≤ work ∧ ∀ v ∈ stock, v ∈ available := by
  induction run with
  | start => exact ⟨0,[1],by decide +revert,by decide,fun _ h => h⟩
  | @step r w old prior batch legal fits ih =>
    obtain ⟨cost,available,occurs,le,sub⟩ := ih (by omega)
    let choices := ((List.range (2^(r+1))).map (·+1)).filter fun v =>
      (outputs s available).testBit v && !(available.contains v)
    obtain ⟨take,mem,size,keep⟩ := covered choices batch (7-cost) (by omega)
    refine ⟨_,_,List.mem_flatMap.mpr ⟨_,occurs,List.mem_map.mpr ⟨take,mem,rfl⟩⟩,by omega,?_⟩
    intro v hv
    by_cases oldHit : v ∈ available
    · exact List.mem_append_right _ oldHit
    · have fresh := (List.mem_append.mp hv).resolve_right (fun h => oldHit (sub _ h))
      have lim := bounds (Run.step prior batch legal fits) hv
      have pos : v ∈ (List.range (2^(r+1))).map (·+1) :=
        List.mem_map.mpr ⟨v-1,List.mem_range.mpr (by omega),by omega⟩
      exact List.mem_append_left _ (keep v fresh (by simp [choices,pos,oldHit,recorded sub (legal _ fresh)]))

private def leaf (s : Bool) (entry : Nat × List Nat) : Bool :=
  let mask := outputs s entry.2
  let deficits := (List.range 22).filter fun d => mask.testBit (64-d)
  deficits.all fun i => singleCost s i ≤ entry.1+1 &&
    deficits.all fun j => pairCost s i j ≤ entry.1+2

def inspect (s : Bool) : Nat → Nat → Nat × List Nat → Bool
  | 0, _, entry => leaf s entry
  | rest+1, r, entry => (extensions s r entry).all (inspect s rest (r+1))

theorem check_cons {p : α → Bool} {x : α} {xs : List α} (head : p x) (tail : xs.all p) :
    (x::xs).all p := by simp [head,tail]

private theorem inspect_covers (r remaining : Nat) (h : (prefixes s r).all (inspect s remaining r)) :
    (prefixes s (r+remaining)).all (leaf s) := by
  induction remaining generalizing r with
  | zero => exact h
  | succ rem ih =>
    rw [show r+(rem+1) = r+1+rem by omega]
    apply ih (r+1)
    apply List.all_eq_true.mpr
    intro item mem
    obtain ⟨entry,occurs,produced⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (List.all_eq_true.mp h _ occurs) _ produced

theorem five_of_check (checked : inspect s 5 0 (0,[1])) (run : Run s width 5 work stock) (i j : Fin 22)
    (left : Gate s stock (64-i.val)) (right : Gate s stock (64-j.val)) :
    singleCost s i ≤ work+1 ∧ pairCost s i j ≤ work+2 := by
  by_cases small : work ≤ 7
  · obtain ⟨cost,available,mem,le,sub⟩ := prefix_covers run small
    have all := inspect_covers 0 5 (s := s) (by simpa [prefixes] using checked)
    have cert := List.all_eq_true.mp all _ mem
    have hi := recorded sub left
    have hj := recorded sub right
    simp only [leaf,List.all_eq_true,List.mem_filter,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq] at cert
    obtain ⟨one,two⟩ := cert _ ⟨i.isLt,hi⟩
    have both := two _ ⟨j.isLt,hj⟩
    omega
  · have limits (model : Bool) (a b : Fin 22) : singleCost model a ≤ 8 ∧ pairCost model a b ≤ 10 := by
      revert model a b; decide +kernel
    have := limits s i j
    omega

end Chains.Joint

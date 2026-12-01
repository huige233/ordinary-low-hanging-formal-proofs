import Chains.Model

namespace Chains.Erasure

theorem fresh_sources (run : Run signed width depth work stock) (large : 2 < 2^depth)
    (small : deficit ≤ 2) :
    Gate signed stock (2^(depth+1)-deficit) ↔
      ∃ part ≤ deficit, 2^depth-part ∈ stock ∧ 2^depth-(deficit-part) ∈ stock := by
  constructor
  · intro gate
    obtain ⟨part,_,left,right⟩ := deficit_parents run (by omega) gate
    exact ⟨part.val,by have := part.isLt; omega,left,right⟩
  · rintro ⟨part,le,left,right⟩
    have sum := Gate.add (signed := signed) left right
    rwa [Nat.pow_succ, show 2^depth*2-deficit =
      (2^depth-part)+(2^depth-(deficit-part)) by omega]

inductive Stage where | first | second | mature
deriving DecidableEq

abbrev Mask := Fin 8
abbrev Move := Fin 27
abbrev Fee := Option Nat

def copies (move : Move) (slot : Nat) := move.val / 3^slot % 3

def allowed (stage : Stage) (mask : Mask) (slot : Nat) : Bool :=
  match stage, slot with
  | .first, 0 => true
  | .second, 0 | .second, 1 => mask.val.testBit 0
  | .second, 2 => true
  | .mature, 0 => mask.val.testBit 0
  | .mature, 1 => mask.val.testBit 0 && mask.val.testBit 1
  | .mature, 2 => mask.val.testBit 1 || (mask.val.testBit 0 && mask.val.testBit 2)
  | _, _ => false

def valid (stage : Stage) (mask : Mask) (move : Move) : Bool :=
  (List.range 3).all fun slot => copies move slot == 0 || allowed stage mask slot

def after (stage : Stage) (mask : Mask) (move : Move) (lost : Option Nat) : Mask :=
  let held := fun slot =>
    decide ((if lost == some slot then 1 else 0) < copies move slot) ||
    (stage == .first && slot == 1) || (stage == .second && slot == 2 && mask.val.testBit 0)
  ⟨(if held 0 then 1 else 0) + (if held 1 then 2 else 0) + (if held 2 then 4 else 0),
    by split <;> split <;> split <;> decide⟩

def charge (move : Move) := copies move 0 + copies move 1 + copies move 2

def minimum : Fee → Fee → Fee
  | none, other | other, none => other
  | some left, some right => some (min left right)

def worst : Fee → Fee → Fee
  | some left, some right => some (max left right)
  | _, _ => none

def options (move : Move) := (List.range 3).filter fun slot => copies move slot == 1

abbrev Table := Bool → Mask → Fee

def follow (stage : Stage) (table : Table) (armed : Bool) (mask : Mask) (move : Move) : Fee :=
  if valid stage mask move then
    let intact := table armed (after stage mask move none)
    let risks := if armed then options move else []
    let outcome := risks.foldr
      (fun slot other => worst (table false (after stage mask move (some slot))) other) intact
    outcome.map (charge move + ·)
  else none

def step (stage : Stage) (table : Table) : Table := fun armed mask =>
  (List.finRange 27).foldr (fun move best => minimum (follow stage table armed mask move) best) none

def tail : Nat → Table
  | 0 => fun _ mask => if mask.val.testBit 2 then some 0 else none
  | rounds+1 => step .mature (tail rounds)

def fromInput (rounds : Nat) := step .first (step .second (tail rounds)) true 1

def raised (armed : Bool) (extra : Nat) : Nat := (if armed then 4 else 2)*extra

def shift (table : Table) (extra : Nat) : Table := fun armed mask =>
  (table armed mask).map (· + raised armed extra)

def dominates (left right : Fee) : Bool :=
  match left, right with
  | some intact, some erased => decide (erased ≤ intact)
  | _, _ => true

def ordered (stage : Stage) (table : Table) : Bool :=
  (List.finRange 8).all fun mask => (List.finRange 27).all fun move =>
    !valid stage mask move || (options move).all fun slot =>
      dominates (table true (after stage mask move none)) (table false (after stage mask move (some slot)))

private theorem raise_min (left right : Fee) (delta : Nat) :
    minimum (left.map (·+delta)) (right.map (·+delta)) = (minimum left right).map (·+delta) := by
  cases left <;> cases right <;> simp [minimum] <;> omega

private theorem fold_max (intact : Fee) (risks : List Nat) (fee : Nat → Fee) (extra : Nat)
    (order : ∀ slot ∈ risks, dominates intact (fee slot) = true) :
    risks.foldr (fun slot other => worst ((fee slot).map (·+2*extra)) other)
        (intact.map (·+4*extra)) =
      (risks.foldr (fun slot other => worst (fee slot) other) intact).map (·+4*extra) := by
  have values : ∀ (items : List Nat), (∀ slot ∈ items, dominates intact (fee slot) = true) →
      (items.foldr (fun slot other => worst (fee slot) other) intact = none ∨
       items.foldr (fun slot other => worst (fee slot) other) intact = intact) := by
    intro items
    induction items with
    | nil => simp
    | cons head rest ih =>
      intro ok
      have h := ok head (by simp)
      rcases ih (fun s m => ok s (by simp [m])) with eq|eq <;> rw [List.foldr_cons,eq]
      · cases fee head <;> simp [worst]
      · cases intact <;> cases he : fee head <;> simp [he,dominates] at h <;> simp [worst] <;> omega
  induction risks with
  | nil => rfl
  | cons head rest ih =>
    have ok := fun s (m : s ∈ rest) => order s (by simp [m])
    have h := order head (by simp)
    rw [List.foldr_cons,List.foldr_cons,ih ok]
    rcases values rest ok with eq|eq <;> rw [eq] <;> cases intact <;> cases he : fee head <;>
      simp [he,dominates] at h <;> simp [worst] <;> omega

theorem step_shift (ok : ordered stage table = true) :
    step stage (shift table extra) = shift (step stage table) extra := by
  funext armed mask
  simp only [ordered,List.all_eq_true,List.mem_finRange,forall_const] at ok
  have one (move : Move) : follow stage (shift table extra) armed mask move =
      (follow stage table armed mask move).map (·+raised armed extra) := by
    by_cases legal : valid stage mask move = true
    · have ord := ok mask move
      simp only [legal,Bool.not_true,Bool.false_or,List.all_eq_true] at ord
      cases armed with
      | false => simp [follow,legal,shift,Option.map_map,Function.comp_def,Nat.add_assoc]
      | true =>
        simp only [follow,legal,if_true,shift,raised,Bool.false_eq_true,if_false]
        rw [fold_max _ _ _ _ ord]
        simp [Option.map_map,Function.comp_def,Nat.add_assoc]
    · simp [follow,legal]
  change (List.finRange 27).foldr _ none = ((List.finRange 27).foldr _ none).map (·+raised armed extra)
  induction List.finRange 27 with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.foldr_cons]
    rw [ih,one,raise_min]

def base : Table := fun armed mask =>
  if mask.val = 3 || mask.val = 7 then some (if armed then 4 else 2)
  else if mask.val = 5 then some (if armed then 6 else 3) else none

private def single : Table := fun armed mask =>
  if mask.val = 0 || mask.val = 1 || mask.val = 4 then none else some (if armed then 2 else 1)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem one_check : ∀ armed mask, tail 1 armed mask = single armed mask := by decide +kernel
private theorem two_check : ∀ armed mask, step .mature single armed mask = base armed mask := by decide +kernel
private theorem base_check : ∀ armed mask, tail 2 armed mask = base armed mask := by
  have one : tail 1 = single := funext fun armed => funext (one_check armed)
  change ∀ armed mask, step .mature (tail 1) armed mask = _
  rw [one]
  exact two_check

set_option maxRecDepth 16000 in
private theorem mature_order : ordered .mature base = true := by decide +kernel
private theorem second_order : ordered .second base = true := by decide +kernel
private theorem first_order : ordered .first (step .second base) = true := by decide +kernel
private theorem mature_step : ∀ armed mask, step .mature base armed mask = shift base 1 armed mask := by
  decide +kernel
private theorem first_two : step .first (step .second base) true 1 = some 9 := by decide +kernel

theorem tail_formula (extra : Nat) : tail (2+extra) = shift base extra := by
  induction extra with
  | zero => funext armed mask; simp [shift,raised,base_check]
  | succ extra ih =>
    change step .mature (tail (2+extra)) = _
    rw [ih,step_shift mature_order]
    funext armed mask
    simp [shift,mature_step,Option.map_map,Function.comp_def,raised,Nat.mul_succ]
    split <;> simp [Nat.add_assoc,Nat.add_comm]

theorem two_deficit (extra : Nat) : fromInput (2+extra) = some (9+4*extra) := by
  simp [fromInput,tail_formula,step_shift second_order,step_shift first_order,shift,first_two,raised]

private theorem bounded_plateau {credit : Nat → Nat} (bound : ∀ index, credit index ≤ cap)
    (monotone : ∀ index, credit index ≤ credit (index+1)) :
    ∃ start, ∀ later, start ≤ later → credit later = credit start := by
  have ordered {start later : Nat} (le : start ≤ later) : credit start ≤ credit later := by
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    induction extra with
    | zero => exact Nat.le_refl _
    | succ extra ih => exact Nat.le_trans (ih (by omega)) (monotone _)
  have attained (gap start : Nat) (remaining : cap-credit start ≤ gap) :
      ∃ atOrAfter, ∀ later, atOrAfter ≤ later → credit later = credit atOrAfter := by
    induction gap generalizing start with
    | zero =>
      exact ⟨start,fun later le => by have := ordered le; have := bound later; omega⟩
    | succ gap ih =>
      by_cases flat : ∀ later, start ≤ later → credit later = credit start
      · exact ⟨start,flat⟩
      · obtain ⟨later,fail⟩ := Classical.not_forall.mp flat
        have le : start ≤ later := by
          apply Classical.byContradiction; intro absent
          exact fail (fun assumed => False.elim (absent assumed))
        have different : credit later ≠ credit start := fun eq => fail (fun _ => eq)
        have increase := ordered le
        exact ih later (by omega)
  exact attained cap 0 (Nat.sub_le ..)

theorem eventual_step_of_insertion {work : Nat → Nat}
    (range : ∀ k, initial ≤ k → work k ≤ rate*k ∧ rate*k ≤ work k+slack)
    (insert : ∀ k, initial ≤ k → work (k+1) ≤ work k+rate) :
    ∃ start, initial ≤ start ∧ ∀ k, start ≤ k → work (k+1) = work k+rate := by
  let credit := fun index => rate*(initial+index)-work (initial+index)
  have bound (index : Nat) : credit index ≤ slack := by
    have := range (initial+index) (by omega)
    dsimp [credit]; omega
  have mono (index : Nat) : credit index ≤ credit (index+1) := by
    have := range (initial+index) (by omega)
    have := insert (initial+index) (by omega)
    change rate*(initial+index)-work (initial+index) ≤ rate*(initial+index+1)-work (initial+index+1)
    rw [Nat.mul_succ]
    omega
  obtain ⟨first,flat⟩ := bounded_plateau bound mono
  refine ⟨initial+first,by omega,?_⟩
  intro k after
  obtain ⟨index,rfl⟩ := Nat.exists_eq_add_of_le (show initial ≤ k by omega)
  have now := flat index (by omega)
  have next := flat (index+1) (by omega)
  have := range (initial+index) (by omega)
  have nextRange := range (initial+index+1) (by omega)
  dsimp [credit] at now next
  rw [← Nat.add_assoc initial index 1] at next
  rw [Nat.mul_succ] at next nextRange
  omega

theorem eventual_four_of_insertion {work : Nat → Nat}
    (range : ∀ k, initial ≤ k → work k ≤ 4*k ∧ 4*k ≤ work k+slack)
    (insert : ∀ k, initial ≤ k → work (k+1) ≤ work k+4) :
    ∃ start, initial ≤ start ∧ ∀ k, start ≤ k → work (k+1) = work k+4 :=
  eventual_step_of_insertion range insert

end Chains.Erasure

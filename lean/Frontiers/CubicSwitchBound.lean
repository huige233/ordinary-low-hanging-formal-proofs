import Frontiers.CubicClock

set_option autoImplicit false

namespace Frontiers.CubicSwitchBound

open PulseComb CubicClock

private def side : Row := [true,false,false,true,true,false,false,true]
private def center : Row := [false,true,false,true,true,false,true,false]
private def forward : Row := [true,false,false,true,false,true,true,false]
private def backward : Row := forward.map Bool.not

def oddRows (copies : Nat) : List Row :=
  List.replicate copies forward ++ side :: center :: side :: List.replicate copies backward

private theorem run_curvature (copies : Nat) (row : Row) (rest : List Row) (flat : (moments row).second=0) :
    curvature (List.replicate copies row ++ rest) = curvature rest := by
  induction copies with
  | zero => simp
  | succ n ih =>
    change curvature (row :: (List.replicate n row ++ rest)) = _
    have step (tail : List Row) : curvature (row :: tail) = (moments row).second + curvature tail := by simp [curvature]
    rw [step, flat, ih]; omega

private theorem run_cubic (copies : Nat) (row : Row) (rest : List Row) (flat : (moments row).second=0)
    (stride phase : Int) : cubicMoment stride phase (List.replicate copies row ++ rest) =
      copies * (stride * third row) + cubicMoment stride (phase+copies) rest := by
  induction copies generalizing phase with
  | zero => simp
  | succ n ih =>
    change stride * third row + 3 * phase * (moments row).second +
      cubicMoment stride (phase+1) (List.replicate n row ++ rest) = _
    rw [flat, ih]
    have index : phase+1+(n:Int) = phase+((n+1:Nat):Int) := by omega
    rw [index]; grind

private theorem row_facts : EightRow side ∧ EightRow center ∧ EightRow forward ∧ EightRow backward ∧
    (moments side).second=8 ∧ (moments center).second= -16 ∧ (moments forward).second=0 ∧
    (moments backward).second=0 ∧ third side=84 ∧ third center= -168 ∧ third forward= -48 ∧ third backward=48 := by
  unfold EightRow Balanced; decide +kernel

theorem odd_rows_refocus (copies : Nat) : (oddRows copies).length = 2*copies+3 ∧
    (∀ row ∈ oddRows copies, EightRow row) ∧ CubicClock.Refocuses (2*copies+3) (oddRows copies) := by
  obtain ⟨goodSide,goodCenter,goodForward,goodBackward,sideTwo,centerTwo,forwardTwo,backTwo,sideThree,
    centerThree,forwardThree,backThree⟩ := row_facts
  have members : ∀ row ∈ oddRows copies, EightRow row := by
    intro row occurs
    simp [oddRows] at occurs; grind
  refine ⟨by simp [oddRows]; omega, members, ?_⟩
  apply (CubicClock.refocuses_iff_moments (by omega) _).mpr
  refine ⟨fun row occurs => (members row occurs).2, ?_, ?_⟩
  · unfold oddRows
    rw [run_curvature _ _ _ forwardTwo]
    have last := run_curvature copies backward [] backTwo
    simp only [List.append_nil] at last
    have step (row : Row) (tail : List Row) : curvature (row :: tail) = (moments row).second + curvature tail := by simp [curvature]
    simp only [step,last,sideTwo,centerTwo]; decide
  · unfold oddRows
    rw [run_cubic _ _ _ forwardTwo]
    have last (phase : Int) := run_cubic copies backward [] backTwo ((2*copies+3:Nat):Int) phase
    simp only [List.append_nil,cubicMoment] at last
    simp only [cubicMoment, last, sideTwo, centerTwo, sideThree, centerThree, forwardThree, backThree]
    grind

private def transitionCost (first : Row) : List Row → Nat
  | [] => 0
  | next :: rest => mismatches first next + transitionCost next rest

private def endRow (first : Row) : List Row → Row
  | [] => first
  | next :: rest => endRow next rest

private theorem chronological_edges (first : Row) (rest : List Row) (sizes : ∀ row ∈ rest, row.length = first.length) :
    pulses (clockSequence first rest) = transitionCost first rest + mismatches (endRow first rest) first.tail := by
  rw [clock_sequence_pulses first rest sizes]
  clear sizes
  unfold clockPulses
  congr 1
  · induction rest generalizing first with
    | nil => rfl
    | cons next tail ih => exact congrArg (mismatches first next + ·) (ih next)
  · congr 1
    induction rest generalizing first with
    | nil => rfl
    | cons next tail ih => exact ih next

private theorem same_run (first : Row) (copies : Nat) (rest : List Row) :
    transitionCost first (List.replicate copies first ++ rest) = transitionCost first rest ∧
    endRow first (List.replicate copies first ++ rest) = endRow first rest := by
  have dist : mismatches first first = 0 := by
    induction first with | nil => rfl | cons bit tail ih => simp [mismatches, ih]
  induction copies with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ,transitionCost,endRow,dist] using ih

theorem odd_rows_switches (copies : Nat) : ∃ first rest, oddRows copies = first :: rest ∧
    pulses (clockSequence first rest) = if copies = 0 then 12 else 18 := by
  cases copies with
  | zero => exact ⟨side, [center,side],rfl,by decide⟩
  | succ n =>
    let rest := List.replicate n forward ++ side :: center :: side :: backward :: List.replicate n backward
    have shape : oddRows (n+1) = forward::rest := by rfl
    have members := (odd_rows_refocus (n+1)).2.1
    rw [shape] at members
    refine ⟨forward,rest,shape,?_⟩
    rw [chronological_edges forward rest (fun row occurs => (members row (by simp [occurs])).1.trans (members forward (by simp)).1.symm)]
    dsimp only [rest]
    rw [(same_run forward n _).1,(same_run forward n _).2]
    simp only [transitionCost,endRow]
    have last := same_run backward n []
    simp only [List.append_nil,transitionCost,endRow] at last
    rw [last.1,last.2]
    simp only [Nat.succ_ne_zero, if_false]; decide

theorem odd_uniform_upper_bound (phases : Nat) (odd : phases%2=1) (size : 3≤phases) :
    ∃ first rest, (first::rest).length=phases ∧ (∀ row ∈ first::rest, EightRow row) ∧
      CubicClock.Refocuses phases (first::rest) ∧ pulses (clockSequence first rest) ≤ 18 := by
  let copies := (phases-3)/2
  have count : 2*copies+3 = phases := by dsimp only [copies]; omega
  obtain ⟨first,rest,shape,pulse⟩ := odd_rows_switches copies
  have spec := odd_rows_refocus copies
  rw [shape,count] at spec
  exact ⟨first,rest,spec.1,spec.2.1,spec.2.2,by split at pulse <;> omega⟩

private abbrev Label := Fin 8

private def labelRow (label : Label) : Row := match label.val with
  | 0 => [true,true,false,false,false,false,true,true]
  | 1 => [true,false,true,false,false,true,false,true]
  | 2 => [true,false,false,true,true,false,false,true]
  | 3 => [true,false,false,true,false,true,true,false]
  | 4 => [false,true,true,false,true,false,false,true]
  | 5 => [false,true,true,false,false,true,true,false]
  | 6 => [false,true,false,true,true,false,true,false]
  | _ => [false,false,true,true,true,true,false,false]

private def bitWords : Nat → List Row
  | 0 => [[]]
  | n+1 => (bitWords n).flatMap fun row => [false :: row, true :: row]

private theorem in_bitWords (row : Row) (n : Nat) : row ∈ bitWords n ↔ row.length=n := by
  induction n generalizing row with
  | zero => simp [bitWords]
  | succ n ih => cases row with
    | nil => simp [bitWords]
    | cons head rest => cases head <;> simp [bitWords,ih]

private theorem label_for {row : Row} (good : EightRow row) : ∃ label : Label, labelRow label=row := by
  have checked : (bitWords 8).all (fun candidate => decide (Balanced candidate → candidate ∈ List.ofFn labelRow))=true := by
    decide +kernel
  have fact := of_decide_eq_true (List.all_eq_true.mp checked row ((in_bitWords row 8).mpr good.1))
  exact List.mem_ofFn.mp (fact good.2)

private theorem labels_for (rows : List Row) (good : ∀ row ∈ rows, EightRow row) :
    ∃ labels : List Label, labels.map labelRow=rows := by
  induction rows with
  | nil => exact ⟨[],rfl⟩
  | cons head rest ih =>
    obtain ⟨label,first⟩ := label_for (good head (by simp))
    obtain ⟨tail,last⟩ := ih (fun row member => good row (by simp [member]))
    exact ⟨label::tail,by simp [first,last]⟩

private def score (phase : Nat) (label : Label) : Nat := match label.val with
  | 0 => 1952 + 4*phase
  | 1 => 1476 + 2*phase
  | 2 => 1238 + phase
  | 3 => 978
  | 4 => 1022
  | 5 => 762 - phase
  | 6 => 524 - 2*phase
  | _ => 48 - 4*phase

private theorem score_equation : ∀ (label : Label) (phase : Fin 11),
    48*(score phase.val label : Int) = 48000 + 1197*(moments (labelRow label)).second +
      2*(11*third (labelRow label) + 3*(phase.val:Int)*(moments (labelRow label)).second) := by decide +kernel

private def scoreSum (phase : Nat) : List Label → Nat
  | [] => 0
  | label::rest => score phase label + scoreSum (phase+1) rest

private theorem total_score (labels : List Label) (phase : Nat) (fits : phase+labels.length≤11) :
    48*(scoreSum phase labels : Int) = 48000*(labels.length:Int) + 1197*curvature (labels.map labelRow) +
      2*cubicMoment 11 (phase:Int) (labels.map labelRow) := by
  induction labels generalizing phase with
  | nil => simp [scoreSum,curvature,cubicMoment]
  | cons label rest ih =>
    simp only [List.length_cons] at fits
    have term := score_equation label ⟨phase,by omega⟩
    dsimp only at term
    have tail := ih (phase+1) (by omega)
    have add (row : Row) (rows : List Row) : curvature (row::rows)=(moments row).second+curvature rows := by simp [curvature]
    simp only [List.map_cons,List.length_cons,scoreSum,Int.natCast_add,Int.natCast_succ,add,cubicMoment]
    simp only [Int.natCast_succ] at tail
    rw [Int.mul_add,term,tail]
    grind

private def steps (left right : Label) : Nat :=
  if left=right then 0 else if left.val+right.val=7 then 2 else 1

private theorem step_cost : ∀ left right : Label, mismatches (labelRow left) (labelRow right)=4*steps left right := by decide +kernel

private def bitUnion (term : Label → Nat) : Nat :=
  term 0 ||| term 1 ||| term 2 ||| term 3 ||| term 4 ||| term 5 ||| term 6 ||| term 7

private theorem bitUnion_hit (term : Label → Nat) {label : Label} {index : Nat} (hit : (term label).testBit index=true) :
    (bitUnion term).testBit index=true := by
  have choice : ∀ tag : Label, tag=0 ∨ tag=1 ∨ tag=2 ∨ tag=3 ∨ tag=4 ∨ tag=5 ∨ tag=6 ∨ tag=7 := by decide
  rcases choice label with h|h|h|h|h|h|h|h <;> subst label <;> simp [bitUnion,Nat.testBit_or,hit]

private abbrev Table := Vector (Vector Nat 5) 8

private def makeTable (entry : Label → Fin 5 → Nat) : Table := Vector.ofFn fun label => Vector.ofFn (entry label)

private def cell (table : Table) (label : Label) (budget : Fin 5) : Nat := table[label.val][budget.val]

private theorem cell_make (entry : Label → Fin 5 → Nat) (label : Label) (budget : Fin 5) :
    cell (makeTable entry) label budget=entry label budget := by simp [cell,makeTable]

private def layer (first : Label) : Nat → Table
  | 0 => makeTable fun last budget =>
      if mismatches (labelRow last) (labelRow first).tail ≤ 4*budget.val+1 then 1 <<< score 10 last else 0
  | n+1 =>
    let previous := layer first n
    makeTable fun current budget => (bitUnion fun next => if steps current next ≤ budget.val then
      cell previous next ⟨budget.val-steps current next,by omega⟩ else 0) <<< score (10-(n+1)) current

private theorem path_bit (first current : Label) (rest : List Label) (budget : Fin 5) (fits : rest.length≤10)
    (cheap : transitionCost (labelRow current) (rest.map labelRow) +
      mismatches (endRow (labelRow current) (rest.map labelRow)) (labelRow first).tail ≤ 4*budget.val+1) :
    (cell (layer first rest.length) current budget).testBit (scoreSum (10-rest.length) (current::rest))=true := by
  induction rest generalizing current budget with
  | nil =>
    simp only [List.map_nil,transitionCost,endRow,Nat.zero_add] at cheap
    simp [layer,cell_make,scoreSum,cheap,Nat.testBit_shiftLeft,Nat.testBit_zero]
  | cons next tail ih =>
    simp only [List.length_cons] at fits
    change mismatches (labelRow current) (labelRow next) + transitionCost (labelRow next) (tail.map labelRow) +
      mismatches (endRow (labelRow next) (tail.map labelRow)) (labelRow first).tail ≤ 4*budget.val+1 at cheap
    rw [step_cost] at cheap
    have allowed : steps current next ≤ budget.val := by omega
    let smaller : Fin 5 := ⟨budget.val-steps current next,by omega⟩
    have tailBit := ih next smaller (by omega) (by dsimp [smaller]; omega)
    let index := scoreSum (10-tail.length) (next::tail)
    let term (label : Label) := if steps current label ≤ budget.val then
      cell (layer first tail.length) label ⟨budget.val-steps current label,by omega⟩ else 0
    have occurs : (term next).testBit index=true := by simpa [term,allowed,index,smaller] using tailBit
    have hit := bitUnion_hit term occurs
    have phase : 10-(tail.length+1)+1=10-tail.length := by omega
    rw [List.length_cons,layer,cell_make,scoreSum,phase,Nat.testBit_shiftLeft]
    change (decide (score (10-(tail.length+1)) current+index ≥ score (10-(tail.length+1)) current) &&
      (bitUnion term).testBit (score (10-(tail.length+1)) current+index-score (10-(tail.length+1)) current))=true
    simp [hit]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem no_low_cost : ∀ first : Label, (cell (layer first 10) first 4).testBit 11000=false := by decide +kernel

theorem eleven_phase_switch_lower_bound {first : Row} {rest : List Row} (valid : AtRounds 11 8 first rest) :
    18 ≤ pulses (clockSequence first rest) := by
  obtain ⟨count,sizes,physical⟩ := valid
  obtain ⟨balanced,curves,cube⟩ := (CubicClock.refocuses_iff_moments (q:=11) (by decide) _).mp physical
  have good (row : Row) (member : row ∈ first::rest) : EightRow row := ⟨sizes row member,balanced row member⟩
  obtain ⟨head,firstShape⟩ := label_for (good first (by simp))
  obtain ⟨tail,restShape⟩ := labels_for rest (fun row member => good row (by simp [member]))
  subst first; subst rest
  have length : tail.length=10 := by simpa using count
  have sum := total_score (head::tail) 0 (by simp [length])
  simp only [List.map_cons,List.length_cons,length] at sum
  change cubicMoment 11 (0:Int) (labelRow head::tail.map labelRow)=0 at cube
  change 48*(scoreSum 0 (head::tail):Int) = 48000*11 + 1197*curvature (labelRow head::tail.map labelRow) +
    2*cubicMoment 11 (0:Int) (labelRow head::tail.map labelRow) at sum
  rw [curves,cube] at sum
  have target : scoreSum 0 (head::tail)=11000 := by omega
  rw [chronological_edges _ _ (fun row member => (sizes row (by simp [member])).trans (sizes _ (by simp)).symm)]
  apply Classical.byContradiction
  intro insufficient
  have cheap : transitionCost (labelRow head) (tail.map labelRow) +
    mismatches (endRow (labelRow head) (tail.map labelRow)) (labelRow head).tail ≤ 17 := by omega
  have hit := path_bit head head tail 4 (by omega) (by simpa using cheap)
  simp only [length,Nat.sub_self,target,no_low_cost] at hit
  contradiction

theorem eleven_phase_shortest_switches : (∃ first rest, AtRounds 11 8 first rest ∧ pulses (clockSequence first rest)=18) ∧
    ∀ first rest, AtRounds 11 8 first rest → 18 ≤ pulses (clockSequence first rest) := by
  obtain ⟨first,rest,count,rows,physical,upper⟩ := odd_uniform_upper_bound 11 (by decide) (by decide)
  have valid : AtRounds 11 8 first rest := ⟨count,fun row member => (rows row member).1,physical⟩
  exact ⟨⟨first,rest,valid,Nat.le_antisymm upper (eleven_phase_switch_lower_bound valid)⟩,fun _ _ => eleven_phase_switch_lower_bound⟩

end Frontiers.CubicSwitchBound

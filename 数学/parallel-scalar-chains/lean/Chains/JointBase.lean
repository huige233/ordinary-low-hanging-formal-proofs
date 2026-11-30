import Lean
import Chains.JointSearch

namespace Chains.Joint

open Lean Elab Command

private def entryTerm (entry : Nat × List Nat) : CommandElabM Term := do
  let values : Array Term := entry.2.toArray.map quote
  `(($(quote entry.1), [$[$values],*]))

private def branchName (signed : Bool) (round : Nat) (entry : Nat × List Nat) : Ident :=
  let values := String.intercalate "_" (entry.2.map toString)
  mkIdent (.mkSimple s!"check_{signed}_{round}_{entry.1}_{values}")

set_option maxRecDepth 10000 in
elab "certify_initial_rounds" : command => do
  for signed in [false,true] do
    let model ← if signed then `(true) else `(false)
    let mut levels := #[[(0,[1])]]
    for round in [:4] do
      let successors := levels[round]!.flatMap (extensions signed round)
      levels := levels.push successors.eraseDups
    for round in [4,3,2,1,0] do
      let depth := quote round
      let remaining := quote (5-round)
      for entry in levels[round]! do
        let name := branchName signed round entry
        let arg ← entryTerm entry
        let statement ← `(inspect $model $remaining $depth $arg = true)
        if round == 4 then
          elabCommand (← `(theorem $name : $statement := by decide +kernel))
        else
          let children := extensions signed round entry
          let pred ← `(inspect $model $(quote (4-round)) $(quote (round+1)))
          let mut proof ← `(show ([] : List (Nat × List Nat)).all $pred = true from rfl)
          for child in children.reverse do
            let childProof := branchName signed (round+1) child
            proof ← `(check_cons (p := $pred) $childProof $proof)
          elabCommand (← `(theorem $name : $statement := $proof))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
set_option Elab.async false in
certify_initial_rounds

theorem checked (s : Bool) : inspect s 5 0 (0,[1]) = true := by
  cases s
  · exact check_false_0_0_1
  · exact check_true_0_0_1

theorem five (run : Run s width 5 work stock) (i j : Fin 22)
    (left : Gate s stock (64-i.val)) (right : Gate s stock (64-j.val)) :
    singleCost s i ≤ work+1 ∧ pairCost s i j ≤ work+2 := by
  exact five_of_check (checked s) run i j left right

end Chains.Joint

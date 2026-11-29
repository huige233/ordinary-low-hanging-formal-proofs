import Chains.Model

namespace Chains

open Lean.Grind

theorem gate_on_points {G : Type} [IntModule G] (point : G) (gate : Gate signed stock value) :
    ∃ left ∈ stock, ∃ right ∈ stock,
      value • point = left • point + right • point ∨
      (signed = true ∧ value • point = left • point - right • point) := by
  cases gate with
  | @add left right hl hr =>
    exact ⟨left,hl,right,hr,Or.inl (NatModule.add_nsmul left right point)⟩
  | @sub left right on hl hr lt =>
    refine ⟨left,hl,right,hr,Or.inr ⟨on,?_⟩⟩
    apply Eq.symm
    rw [AddCommGroup.sub_eq_iff, ← NatModule.add_nsmul, Nat.sub_add_cancel (by omega)]

end Chains

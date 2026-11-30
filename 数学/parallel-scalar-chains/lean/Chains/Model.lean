import Std

namespace Chains

inductive Gate (signed : Bool) (stock : List Nat) : Nat → Prop where
  | add {left right} : left ∈ stock → right ∈ stock → Gate signed stock (left + right)
  | sub {left right} : signed = true → left ∈ stock → right ∈ stock → right < left →
      Gate signed stock (left - right)

inductive Run (signed : Bool) (width : Nat) : Nat → Nat → List Nat → Prop where
  | start : Run signed width 0 0 [1]
  | step {depth work stock} (prior : Run signed width depth work stock) (batch : List Nat)
      (legal : ∀ value ∈ batch, Gate signed stock value) (fits : batch.length ≤ width) :
      Run signed width (depth + 1) (work + batch.length) (batch ++ stock)

def Feasible (signed : Bool) (width depth budget target : Nat) : Prop :=
  ∃ work stock, Run signed width depth work stock ∧ target ∈ stock ∧ work ≤ budget

theorem bounds (run : Run signed width depth work stock) (mem : value ∈ stock) :
    0 < value ∧ value ≤ 2^depth := by
  induction run generalizing value with
  | start => simp_all
  | @step depth work stock prior batch legal _ ih =>
    rw [Nat.pow_succ]
    rcases List.mem_append.mp mem with fresh | old
    · cases legal _ fresh with
      | add ha hb => have := ih ha; have := ih hb; omega
      | sub _ ha hb _ => have := ih ha; have := ih hb; omega
    · have := ih old; omega

theorem distinct_cost {batch : List Nat} (ha : a ∈ batch) (hb : b ∈ batch) (hne : a ≠ b) :
    2 ≤ batch.length := by
  cases batch with
  | nil => simp at ha
  | cons head tail => cases tail <;> simp_all

theorem high_parents (run : Run signed width depth work stock)
    (high : 2^depth < value) (gate : Gate signed stock value) :
    ∃ left ∈ stock, ∃ right ∈ stock, value = left + right := by
  cases gate with
  | add ha hb => exact ⟨_, ha, _, hb, rfl⟩
  | sub _ ha _ _ => have := bounds run ha; omega

theorem deficit_parents (prior : Run s width r work stock) (large : d < 2^r)
    (gate : Gate s stock (2^(r+1)-d)) :
    ∃ part : Fin (d+1), part.val ≤ d-part.val ∧
      2^r-part.val ∈ stock ∧ 2^r-(d-part.val) ∈ stock := by
  rw [Nat.pow_succ] at gate
  obtain ⟨left,hl,right,hr,total⟩ := high_parents prior (by omega) gate
  have bl := (bounds prior hl).2
  have br := (bounds prior hr).2
  by_cases order : right ≤ left
  · refine ⟨⟨2^r-left,by omega⟩,by dsimp; omega,?_,?_⟩
    · simpa only [show 2^r-(2^r-left) = left by omega] using hl
    · simpa only [show 2^r-(d-(2^r-left)) = right by omega] using hr
  · refine ⟨⟨2^r-right,by omega⟩,by dsimp; omega,?_,?_⟩
    · simpa only [show 2^r-(2^r-right) = right by omega] using hr
    · simpa only [show 2^r-(d-(2^r-right)) = left by omega] using hl

end Chains

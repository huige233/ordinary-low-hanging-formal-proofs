import Chains.Model

namespace Chains.Small

private def costs : Bool → Nat → Nat
  | _, 0 => 0x0
  | _, 1 => 0x248
  | _, 2 => 0x4d2692489488
  | _, 3 => 0x76471bb2d92495c6db9636db71b4d291b69271b48971b488
  | false, 4 => 0x9f6bad9ad964fbffffdb6db6deedb6b6db6ddf5db6badb6dbf69ad965924df6d76b6db6dbf6ba5964924bf6bac9649249ad96476471bdaeb6db24924bad96491c6dbbadb649236db9ad96471b4d2bad96491b6929ad96471b4899ad96471b488
  | true, 4 => 0x9f6bad96d964fbffffdb6db6deedb6b6db6ddf5db6badb6dbf69ad965924df6d76b6db6dbf6ba5964924bf6bac9649249ad96472471bbaeb6d924924bad96491c6dbbadb649236db9ad96471b4d2bad96491b6929ad96471b4899ad96471b488
  | _, _ => 0x0

def bound (signed : Bool) (depth left right : Nat) : Nat :=
  ((costs signed depth) >>> (3*((left-1)*2^depth + (right-1)))) % 8

private structure Source where
  first : Nat
  second : Nat
  value : Nat
  paid : Bool
  deriving DecidableEq

private def sources (signed : Bool) (cap : Nat) : List Source :=
  let values := (List.range cap).map (·+1)
  values.flatMap fun a =>
    [⟨a,a,a,false⟩] ++ values.flatMap fun b =>
      [⟨a,b,a+b,true⟩] ++ (if signed && b < a then [⟨a,b,a-b,true⟩] else [])

private theorem seen (run : Run signed width depth work stock)
    (legal : ∀ value ∈ batch, Gate signed stock value) (mem : value ∈ batch ++ stock) :
    ∃ src ∈ sources signed (2^depth), src.first ∈ stock ∧ src.second ∈ stock ∧
      src.value = value ∧ (src.paid = true → value ∈ batch) := by
  have occurs {v : Nat} (hv : v ∈ stock) : v ∈ (List.range (2^depth)).map (·+1) := by
    have := bounds run hv
    exact List.mem_map.mpr ⟨v-1, List.mem_range.mpr (by omega), by omega⟩
  rcases List.mem_append.mp mem with fresh | old
  · cases legal _ fresh with
    | add ha hb =>
      refine ⟨⟨_,_,_,true⟩, ?_, ha, hb, rfl, fun _ => fresh⟩
      simp only [sources, List.mem_flatMap, List.mem_append]
      exact ⟨_, occurs ha, Or.inr ⟨_, occurs hb, Or.inl (by simp)⟩⟩
    | sub on ha hb lt =>
      refine ⟨⟨_,_,_,true⟩, ?_, ha, hb, rfl, fun _ => fresh⟩
      simp only [sources, List.mem_flatMap, List.mem_append]
      exact ⟨_, occurs ha, Or.inr ⟨_, occurs hb, Or.inr (by simp [on,lt])⟩⟩
  · refine ⟨⟨_,_,_,false⟩, ?_, old, old, rfl, by simp⟩
    apply List.mem_flatMap.mpr
    exact ⟨_, occurs old, List.mem_append.mpr (Or.inl (by simp))⟩

private def charge (a b : Source) : Nat :=
  if a.value = b.value then max a.paid.toNat b.paid.toNat else a.paid.toNat + b.paid.toNat

private def check (signed : Bool) (depth : Nat) : Bool :=
  let choices := sources signed (2^depth)
  choices.all fun a => choices.all fun b =>
    let parents := [a.first,a.second,b.first,b.second]
    parents.any fun x => parents.any fun y =>
      bound signed (depth+1) a.value b.value ≤ bound signed depth x y + charge a b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem checked (s : Bool) (r : Fin 4) : check s r := by
  revert s r
  decide +kernel

theorem small_bound (run : Run signed width depth work stock) (small : depth ≤ 4)
    (ha : a ∈ stock) (hb : b ∈ stock) : bound signed depth a b ≤ work := by
  induction run generalizing a b with
  | start => simp_all [bound, costs]
  | @step depth work stock prior batch legal fits ih =>
    obtain ⟨sa, ma, xa, ya, va, pa⟩ := seen prior legal ha
    obtain ⟨sb, mb, xb, yb, vb, pb⟩ := seen prior legal hb
    have cert := checked signed ⟨depth, by omega⟩
    change check signed depth = true at cert
    simp only [check, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at cert
    obtain ⟨x, mx, y, my, h⟩ := cert sa ma sb mb
    have sub : ∀ z ∈ [sa.first,sa.second,sb.first,sb.second], z ∈ stock := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h <;> subst z <;> assumption
    have prev := ih (by omega) (sub _ mx) (sub _ my)
    have paid : charge sa sb ≤ batch.length := by
      have one {z : Nat} (hz : z ∈ batch) : 1 ≤ batch.length := by
        cases batch <;> simp_all
      have two (hp : sa.paid = true) (hq : sb.paid = true) (diff : sa.value ≠ sb.value) :=
        distinct_cost (pa hp) (pb hq) (by simpa [va,vb] using diff)
      unfold charge
      split <;> cases hpa : sa.paid <;> cases hpb : sb.paid <;> simp only [Bool.toNat] <;>
        first | exact Nat.zero_le _ | exact two hpa hpb (by assumption)
              | exact one (pa hpa) | exact one (pb hpb)
    rw [va,vb] at h
    omega

end Chains.Small

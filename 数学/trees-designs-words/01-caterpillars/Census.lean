import Caterpillar
import Std.Data.HashMap

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine.Census

private structure Four (α : Type) where
  zero : α
  one : α
  two : α
  three : α
  deriving Inhabited

private def neighbors {α : Type} [Add α] [Mul α] (outer inner : Four α) : Four α :=
  ⟨(outer.one + outer.two + outer.three) * inner.zero,
   (outer.zero + outer.two + outer.three) * inner.one,
   (outer.zero + outer.one + outer.three) * inner.two,
   (outer.zero + outer.one + outer.two) * inner.three⟩

private def combine {α : Type} [Add α] [Mul α] (left right : Four α) : α :=
  left.zero * (right.one + right.two + right.three) + left.one * (right.zero + right.two + right.three) +
  left.two * (right.zero + right.one + right.three) + left.three * (right.zero + right.one + right.two)

private def vector (f : ℕ → ℚ) : Four ℚ := ⟨f 0, f 1, f 2, f 3⟩

private theorem group (x y z w : ℕ → ℚ) :
    ∑ c ∈ spines, x c.1 * y c.2.1 * z c.2.2.1 * w c.2.2.2 =
      combine (neighbors (vector x) (vector y)) (neighbors (vector w) (vector z)) := by
  simp [spines, Finset.sum_filter, Finset.sum_product, palette, combine, neighbors, vector]
  ring

private def weights (n : ℕ) : Four ℕ := ⟨14 ^ n, 2 * 13 ^ n, 4 * 11 ^ n, 8 * 7 ^ n⟩

private def pairTable : Array (Four ℕ) := Array.ofFn fun j : Fin 9409 =>
  neighbors (weights (j.val / 97)) (weights (j.val % 97))

private def pair (x y : ℕ) : Four ℕ :=
  if h : x < 97 ∧ y < 97 then pairTable[x * 97 + y]'(by simp [pairTable]; omega)
  else neighbors (weights x) (weights y)

private theorem pair_eq (x y : ℕ) : pair x y = neighbors (weights x) (weights y) := by
  unfold pair
  split
  · rename_i h
    simp only [pairTable, Array.getElem_ofFn]
    rw [show (x * 97 + y) / 97 = x by omega, show (x * 97 + y) % 97 = y by omega]
  · rfl

def score (s : Spine) : ℕ := combine (pair s.1 s.2.1) (pair s.2.2.2 s.2.2.1)

private noncomputable def rationalWeight (n c : ℕ) : ℚ := (2 : ℚ) ^ c * ((leafFactor c).eval 2) ^ n

theorem score_eq (x y z w : ℕ) : (ordinary (x, y, z, w)).eval 2 = (score (x, y, z, w) : ℚ) := by
  rw [transfer, eval_finset_sum]
  trans ∑ c ∈ spines, rationalWeight x c.1 * rationalWeight y c.2.1 * rationalWeight z c.2.2.1 * rationalWeight w c.2.2.2
  · apply Finset.sum_congr rfl
    intro c _
    simp [term, monomialSum, weight, rationalWeight, pow_add]
    ring
  rw [group]
  simp only [score, pair_eq, combine, neighbors, vector, weights, rationalWeight]
  norm_num [leafFactor, palette]

private theorem at_one (n : ℕ) (c : ℕ) (hc : c ∈ palette) : ((leafFactor c).eval 1) ^ n = (3 : ℚ) ^ n := by
  simp [palette] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num [leafFactor, palette]

theorem count_at_one (x y z w : ℕ) : (ordinary (x,y,z,w)).eval 1 = (108 : ℚ) * 3 ^ (x+y+z+w) := by
  rw [transfer, eval_finset_sum]
  trans ∑ _ ∈ spines, (3 : ℚ) ^ (x+y+z+w)
  · apply Finset.sum_congr rfl
    intro c h
    obtain ⟨⟨a, b, d, e⟩, _⟩ := spines_iff.mp h
    simp [term, monomialSum, at_one, a, b, d, e, pow_add]
  simp [spine_count]

private def canonical (x y z w : ℕ) : Prop := x < w ∨ (x = w ∧ y ≤ z)

private instance (x y z w : ℕ) : Decidable (canonical x y z w) := inferInstanceAs (Decidable (_ ∨ _))

private def family (n : ℕ) : List Spine := (List.range (n+1)).bind fun x =>
  (List.range (n-x+1)).bind fun y => (List.range (n-x-y+1)).filterMap fun z =>
    let w := n-x-y-z
    if 0 < x ∧ 0 < w ∧ canonical x y z w then some (x,y,z,w) else none

private theorem in_family {x y z w n : ℕ} (total : x+y+z+w = n) (hx : 0 < x) (hw : 0 < w)
    (order : canonical x y z w) : (x,y,z,w) ∈ family n := by
  simp only [family, List.mem_bind, List.mem_range, List.mem_filterMap]
  refine ⟨x, by omega, y, by omega, z, by omega, ?_⟩
  simp [show n-x-y-z = w by omega, hx, hw, order]

private def rows (n : ℕ) := (family n).map (fun s => (s, score s))

private def decoder (pairs : List (Spine × ℕ)) : Std.HashMap ℕ Spine :=
  pairs.foldl (fun table row => table.insert row.2 row.1) {}

private def layerOK (n : ℕ) : Bool :=
  let pairs := rows n
  let table := decoder pairs
  pairs.all fun row => table.get? row.2 == some row.1

private theorem layers : (List.range 97).all layerOK = true := by native_decide

private theorem recover {s : Spine} {n : ℕ} (bound : n ≤ 96) (member : s ∈ family n) :
    (decoder (rows n)).get? (score s) = some s := by
  have ok := List.all_eq_true.mp layers n (List.mem_range.mpr (by omega))
  have row : (s, score s) ∈ rows n := List.mem_map.mpr ⟨s, member, rfl⟩
  exact (beq_iff_eq _ _).mp (List.all_eq_true.mp ok _ row)

private theorem reverse_score (x y z w : ℕ) : score (x,y,z,w) = score (w,z,y,x) := by
  simp [score, combine]
  ring

private def oriented (x y z w : ℕ) : Spine := if canonical x y z w then (x,y,z,w) else (w,z,y,x)

private theorem oriented_mem {x y z w n : ℕ} (total : x+y+z+w=n) (hx : 0<x) (hw : 0<w) :
    oriented x y z w ∈ family n := by
  unfold oriented
  split
  · exact in_family total hx hw ‹_›
  · apply in_family (by omega) hw hx
    unfold canonical at *
    omega

private theorem oriented_score (x y z w : ℕ) : score (oriented x y z w) = score (x,y,z,w) := by
  unfold oriented
  split
  · rfl
  · exact (reverse_score x y z w).symm

theorem reconstruct_up_to_one_hundred {x y z w x' y' z' w' : ℕ}
    (hx : 0 < x) (hw : 0 < w) (hx' : 0 < x') (hw' : 0 < w')
    (bound : x+y+z+w+4 ≤ 100) (same : ordinary (x,y,z,w) = ordinary (x',y',z',w')) :
    (x,y,z,w) = (x',y',z',w') ∨ (x,y,z,w) = (w',z',y',x') := by
  have one := congrArg (eval (1 : ℚ)) same
  simp only [count_at_one] at one
  have powers : (3 : ℕ) ^ (x+y+z+w) = 3 ^ (x'+y'+z'+w') := by exact_mod_cast (show (3 : ℚ) ^ (x+y+z+w) = 3 ^ (x'+y'+z'+w') by linarith)
  have total := Nat.pow_right_injective (by decide : 2 ≤ 3) powers
  have two := congrArg (eval (2 : ℚ)) same
  simp only [score_eq] at two
  have equalScore : score (x,y,z,w) = score (x',y',z',w') := by exact_mod_cast two
  let n := x+y+z+w
  have h1 := recover (n:=n) (by dsimp [n]; omega) (oriented_mem rfl hx hw)
  have h2 := recover (n:=n) (by dsimp [n]; omega) (oriented_mem total.symm hx' hw')
  rw [oriented_score] at h1 h2
  rw [equalScore, h2] at h1
  have eqs := (Option.some.inj h1).symm
  unfold oriented at eqs
  split at eqs <;> split at eqs <;> simp_all [Prod.mk.injEq]

end FourSpine.Census

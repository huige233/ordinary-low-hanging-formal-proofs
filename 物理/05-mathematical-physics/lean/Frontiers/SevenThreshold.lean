import Lean

set_option autoImplicit false

namespace Frontiers.SevenThreshold

open Std Lean.Grind

variable {S : Type} [CommRing S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

private theorem nonneg_of_scaled {scale value : S} (positive : 0 < scale)
    (bound : 0 ≤ scale * value) : 0 ≤ value := by
  apply Classical.byContradiction
  intro negative
  have h := OrderedRing.mul_pos positive (show 0 < -value by grind)
  grind

theorem balanced_certificate {U : S} (hU : 1 ≤ U) :
    ∀ z : S, 0 ≤ z → 4 * (U + 2*z) ≤ (2 : S)^2 * U * (1+z)^2 := by
  intro z hz
  have linear := OrderedRing.mul_nonneg (show 0 ≤ U-1 by grind) hz
  have quadratic := OrderedRing.mul_nonneg (show 0 ≤ U by grind)
    (show 0 ≤ z^2 from OrderedRing.sq_nonneg)
  grind

theorem interior_certificate {K U : S} (hu : 0 < U) (h : K*U = 1+U^2) :
    ∀ z : S, 0 ≤ z → 4*(U+K*z) ≤ K^2*U*(1+z)^2 := by
  intro z _
  have square : 0 ≤ (K*U*(1+z)-2)^2 := OrderedRing.sq_nonneg
  have identity : U*(K^2*U*(1+z)^2-4*(U+K*z)) =
      (K*U*(1+z)-2)^2 := by grind
  have := nonneg_of_scaled hu (show 0 ≤ U*(K^2*U*(1+z)^2-4*(U+K*z)) by rw [identity]; exact square)
  grind

def InteriorRoot (a product rho : S) : Prop :=
  0 < rho ∧ product*rho^2 < 1 ∧ (a*rho)*(product*rho^2) = 1+(product*rho^2)^2

omit [LE S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S] in
theorem interior_quartic {a product rho : S} (root : InteriorRoot a product rho) :
    product^2*rho^4-a*product*rho^3+1 = 0 := by
  obtain ⟨_, _, h⟩ := root
  grind

private theorem descending_branch {k₁ k₂ u₁ u₂ : S} (pos₁ : 0 < u₁) (pos₂ : 0 < u₂)
    (cap₁ : u₁ < 1) (cap₂ : u₂ < 1) (eq₁ : k₁*u₁ = 1+u₁^2) (eq₂ : k₂*u₂ = 1+u₂^2)
    (larger : u₁ < u₂) : k₂ < k₁ := by
  have leprod := OrderedRing.mul_pos pos₁ (show 0 < 1-u₂ by grind)
  have neg := OrderedRing.mul_pos (show 0 < u₂-u₁ by grind) (show 0 < 1-u₁*u₂ by grind)
  have id : (k₂-k₁)*(u₁*u₂) = (u₂-u₁)*(u₁*u₂-1) := by grind
  apply Classical.byContradiction
  intro opposite
  have hn := OrderedRing.mul_nonneg (show 0 ≤ k₂-k₁ by grind)
    (show 0 ≤ u₁*u₂ by have := OrderedRing.mul_pos pos₁ pos₂; grind)
  grind

private theorem no_larger_root {a product first second : S} (ha : 0 < a) (hb : 0 < product)
    (left : InteriorRoot a product first) (right : InteriorRoot a product second) : ¬ first < second := by
  obtain ⟨pf, cf, ef⟩ := left
  obtain ⟨ps, cs, es⟩ := right
  intro less
  have pf' := OrderedRing.mul_pos hb (OrderedRing.mul_pos pf pf)
  have ps' := OrderedRing.mul_pos hb (OrderedRing.mul_pos ps ps)
  have diff := OrderedRing.mul_pos hb (OrderedRing.mul_pos (show 0 < second-first by grind)
    (show 0 < second+first by grind))
  have dk := OrderedRing.mul_pos ha (show 0 < second-first by grind)
  have impossible := descending_branch (show 0 < product*first^2 by grind)
    (show 0 < product*second^2 by grind) cf cs ef es (by grind)
  grind

theorem interior_root_unique {a product first second : S} (ha : 0 < a) (hb : 0 < product)
    (left : InteriorRoot a product first) (right : InteriorRoot a product second) : first = second := by
  have forward := no_larger_root ha hb left right
  have backward := no_larger_root ha hb right left
  grind

def OrderComplete (F : Type) [LE F] : Prop :=
  ∀ below : F → Prop, (∃ x, below x) → (∃ top, ∀ x, below x → x ≤ top) →
    ∃ sup, (∀ x, below x → x ≤ sup) ∧ (∀ top, (∀ x, below x → x ≤ top) → sup ≤ top)

section Existence

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

private def residual (m x : F) := x^3-m*(1+x^2)^2

private theorem unit_product {x y : F} (hx : 0 ≤ x) (capx : x ≤ 1) (capy : y ≤ 1) : x*y ≤ 1 := by
  have h := OrderedRing.mul_nonneg hx (show 0 ≤ 1-y by grind)
  grind

private theorem one_sided_bound {m x y : F} (hm : 0 ≤ m) (hx : 0 ≤ x) (order : x ≤ y)
    (cap : y ≤ 1) : residual m y-residual m x ≤ 3*(y-x) := by
  have sx := unit_product hx (show x ≤ 1 by grind) (show x ≤ 1 by grind)
  have xy := unit_product hx (show x ≤ 1 by grind) cap
  have sy := unit_product (show 0 ≤ y by grind) cap cap
  have xx : 0 ≤ x^2 := OrderedRing.sq_nonneg
  have yy : 0 ≤ y^2 := OrderedRing.sq_nonneg
  have positive := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm (show 0 ≤ x+y by grind))
    (show 0 ≤ 2+x^2+y^2 by grind)
  have slope : 0 ≤ 3-(x^2+x*y+y^2-m*(x+y)*(2+x^2+y^2)) := by grind
  have h := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) slope
  unfold residual
  grind

private theorem pos_inv {x : F} (hx : 0 < x) : 0 < x⁻¹ := by
  have cancel := Field.mul_inv_cancel (show x ≠ 0 by grind)
  apply Classical.byContradiction
  intro h
  have p := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ -x⁻¹ by grind)
  grind

private theorem small_step {room gap : F} (hr : 0 < room) (hg : 0 < gap) :
    ∃ delta : F, 0 < delta ∧ delta < room ∧ 3*delta < gap := by
  classical
  let width := if room ≤ gap then room else gap
  have bounds : 0 < width ∧ width ≤ room ∧ width ≤ gap := by dsimp [width]; split <;> grind
  let delta := width*(4 : F)⁻¹
  have inv := Field.mul_inv_cancel (show (4 : F) ≠ 0 by grind)
  have multiple : 4*delta = width := by dsimp [delta]; grind
  exact ⟨delta, by grind, by grind, by grind⟩

private theorem unit_root (complete : OrderComplete F) {m : F} (hm : 0 < m) (cap : 4*m < 1) :
    ∃ x : F, 0 < x ∧ x < 1 ∧ x^3 = m*(1+x^2)^2 := by
  let below := fun x : F => 0 ≤ x ∧ x ≤ 1 ∧ residual m x ≤ 0
  have start : below 0 := by dsimp [below, residual]; grind
  have finish : 0 < residual m 1 := by dsimp [residual]; grind
  obtain ⟨s, upper, least⟩ := complete below ⟨0,start⟩ ⟨1,fun _ hx => hx.2.1⟩
  have hs := upper 0 start
  have cs := least 1 (fun _ hx => hx.2.1)
  have hn : ¬ residual m s < 0 := by
    intro neg
    have room : 0 < 1-s := by grind
    obtain ⟨d, pd, rd, gd⟩ := small_step room (show 0 < -residual m s by grind)
    have bound := one_sided_bound (show 0 ≤ m by grind) hs (show s ≤ s+d by grind) (show s+d ≤ 1 by grind)
    have h := upper (s+d) ⟨by grind, by grind, by grind⟩
    grind
  have hp : ¬ 0 < residual m s := by
    intro pos
    have rzero : residual m 0 ≤ 0 := start.2.2
    have room : 0 < s := by grind
    obtain ⟨d, pd, rd, gd⟩ := small_step room pos
    have newBound : ∀ x, below x → x ≤ s-d := by
      intro x inSet
      have xs := upper x inSet
      obtain ⟨px, _, fx⟩ := inSet
      have bound := one_sided_bound (show 0 ≤ m by grind) px xs cs
      grind
    have h := least (s-d) newBound
    grind
  have atZero : residual m 0 < 0 := by dsimp [residual]; grind
  have zero : residual m s = 0 := by grind
  exact ⟨s, by grind, by grind, by unfold residual at zero; grind⟩

theorem interior_root_exists (complete : OrderComplete F) {a product : F}
    (ha : 0 < a) (hb : 0 < product) (branch : 4*product < a^2) :
    ∃ rho, InteriorRoot a product rho := by
  let m := product*(a⁻¹)^2
  have ai := pos_inv ha
  have ca := Field.mul_inv_cancel (show a ≠ 0 by grind)
  have pair := OrderedRing.mul_pos ai ai
  have pm : 0 < m := by have h := OrderedRing.mul_pos hb pair; dsimp [m]; grind
  have cm : 4*m < 1 := by
    have h := OrderedRing.mul_pos (show 0 < a^2-4*product by grind) pair
    have id : (a^2-4*product)*(a⁻¹*a⁻¹) = (a*a⁻¹)^2-4*m := by dsimp [m]; grind only
    rw [id, ca] at h; grind
  obtain ⟨u, pu, cu, eq⟩ := unit_root complete pm cm
  have ui := pos_inv pu
  have cancel := Field.mul_inv_cancel (show u ≠ 0 by grind)
  let rho := (1+u^2)*a⁻¹*u⁻¹
  have pr : 0 < rho := OrderedRing.mul_pos (OrderedRing.mul_pos
    (show 0 < 1+u^2 by have : 0 ≤ u^2 := OrderedRing.sq_nonneg; grind) ai) ui
  have ueq : product*rho^2 = u := by dsimp [rho, m] at *; grind
  refine ⟨rho, pr, by rw [ueq]; exact cu, ?_⟩
  rw [ueq]; dsimp [rho]; grind

end Existence

end Frontiers.SevenThreshold

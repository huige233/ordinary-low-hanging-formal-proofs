import Frontiers.Quantum
import Frontiers.SevenThreshold

open Std Lean.Grind Frontiers.Quantum Frontiers.Quantum.Vertex

namespace Frontiers.WernerSeven

variable {Label R : Type} [DecidableEq Label] [Field R]

structure Seven (R : Type) extends Cycle R where
  reverseEdge : Amplitude R

def Seven.support (matrix : Seven R) :=
  (((second, first) : Cell), matrix.reverseEdge) :: matrix.toCycle.support

def edges (matrix : Seven R) (forward middle last : R) :=
  forward * (normSq matrix.u + normSq matrix.reverseEdge) +
    middle * normSq matrix.v + last * normSq matrix.w

def energy (coordinates : List (Coordinate Label)) (matrix : Seven R) :=
  blockScale coordinates * edges matrix (edgeWeight coordinates first second)
    (edgeWeight coordinates second third) (edgeWeight coordinates third first)

omit [DecidableEq Label] in
private theorem flipSep {coordinates : List (Coordinate Label)} {row col : Vertex}
    (sep : Separated coordinates row col) : Separated coordinates col row := by
  obtain ⟨labels, member, diff⟩ := sep
  exact ⟨labels, member, Ne.symm diff⟩

private theorem zeroAt {coordinates : List (Coordinate Label)} {labels : Vertex → Label}
    (member : Coordinate.aligned labels ∈ coordinates) (left right : Cell)
    (zero : localEntry (Scalar := R) (site (.aligned labels) left) (site (.aligned labels) right) = 0) :
    entry (Scalar := R) coordinates left right = 0 := by
  induction coordinates with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with eq | inside
    · subst head; simp only [entry, List.foldr_cons, zero]; grind
    · have tail := ih inside; simp only [entry, List.foldr_cons] at tail ⊢; rw [tail]; grind

private theorem sharedRow (cs : List (Coordinate Label)) (row left right : Vertex)
    (sep : Separated cs left right) : entry (Scalar := R) cs (row,left) (row,right) = 0 := by
  obtain ⟨labels, member, diff⟩ := sep
  apply zeroAt member
  unfold localEntry; simp only [site, Prod.mk.injEq]; grind

private theorem sharedColumn (cs : List (Coordinate Label)) (col left right : Vertex)
    (sep : Separated cs left right) : entry (Scalar := R) cs (left,col) (right,col) = 0 := by
  obtain ⟨labels, member, diff⟩ := sep
  apply zeroAt member
  unfold localEntry; simp only [site, Prod.mk.injEq]; grind

theorem seven_expansion (cs : List (Coordinate Label)) (matrix : Seven R)
    (sep : Cycle.separated cs) : quadratic cs matrix.support =
    blockScale cs * centerForm matrix.a matrix.b matrix.c (centerSign cs first second)
      (centerSign cs first third) (centerSign cs second third) + energy cs matrix := by
  have old := cycle_expansion cs matrix.toCycle sep
  obtain ⟨sab, sbc, sca⟩ := sep
  have sba := flipSep sab
  have ecenter (vertex : Vertex) : entry (Scalar := R) cs (second,first) (vertex,vertex) = 0 := by
    rw [entry_symmetric]; exact center_edge_zero cs vertex second first sba
  have sym : edgeWeight (Scalar := R) cs second first = edgeWeight cs first second := by
    rw [(entry_parameters cs second first).1, (entry_parameters cs first second).1, distance_symmetric cs second first]
  rw [Seven.support, quadratic, old]
  simp only [edge_entry, sym, Cycle.support, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ecenter, adjacent_edges_zero _ _ _ _ sba, sharedRow _ _ _ _ (flipSep sca),
    sharedColumn _ _ _ _ sbc, energy, edges, cycleEdges]
  grind

def IsNull (matrix : Seven R) (firstEntry secondEntry thirdEntry : Amplitude R) : Prop :=
  plus (times matrix.a firstEntry) (times matrix.u secondEntry) = (0,0) ∧
  plus (plus (times matrix.reverseEdge firstEntry) (times matrix.b secondEntry))
    (times matrix.v thirdEntry) = (0,0) ∧
  plus (times matrix.w firstEntry) (times matrix.c thirdEntry) = (0,0)

def Seven.rankAtMostTwo (matrix : Seven R) : Prop :=
  ∃ firstEntry secondEntry thirdEntry : Amplitude R,
    (firstEntry ≠ (0,0) ∨ secondEntry ≠ (0,0) ∨ thirdEntry ≠ (0,0)) ∧
    IsNull matrix firstEntry secondEntry thirdEntry

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem addNN {left right : R} (hl : 0 ≤ left) (hr : 0 ≤ right) : 0 ≤ left+right := by
  have h := OrderedAdd.add_le_add hl hr; grind

private theorem normNN (value : Amplitude R) : 0 ≤ normSq value :=
  addNN OrderedRing.sq_nonneg OrderedRing.sq_nonneg

private theorem nonnegOfProduct {factor value : R} (pos : 0 < factor) (h : 0 ≤ factor*value) : 0 ≤ value := by
  apply Classical.byContradiction; intro neg
  have bad := OrderedRing.mul_pos pos (show 0 < -value by grind)
  grind

private theorem zeroSquare {value : R} (h : value^2 ≤ 0) : value = 0 := by
  by_cases pos : 0 < value
  · have bad := OrderedRing.mul_pos pos pos; grind
  · by_cases neg : value < 0
    · have p : 0 < -value := by grind
      have bad := OrderedRing.mul_pos p p; grind
    · grind

private theorem normZero {value : Amplitude R} (h : normSq value = 0) : value = (0,0) := by
  have a : 0 ≤ value.1^2 := OrderedRing.sq_nonneg
  have b : 0 ≤ value.2^2 := OrderedRing.sq_nonneg
  unfold normSq at h
  exact Prod.ext (zeroSquare (by grind)) (zeroSquare (by grind))

private theorem normPos {value : Amplitude R} (h : value ≠ (0,0)) : 0 < normSq value := by
  have nn := normNN value
  by_cases z : normSq value = 0
  · exact False.elim (h (normZero z))
  · grind

private theorem quotient (value divisor : R) (hd : 0 < divisor) : (value/divisor)*divisor = value := by
  rw [Field.div_eq_mul_inv]
  have hi := Field.mul_inv_cancel (show divisor ≠ 0 by grind)
  grind

private theorem posOfFactor {factor value : R} (hf : 0 < factor) (hp : 0 < factor * value) : 0 < value := by
  apply Classical.byContradiction; intro neg
  have bad := OrderedRing.mul_nonneg (show 0 ≤ factor by grind) (show 0 ≤ -value by grind)
  grind

private theorem signUnit (cs : List (Coordinate Label)) (row col : Vertex) :
    centerSign (Scalar := R) cs row col = 1 ∨ centerSign (Scalar := R) cs row col = -1 := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons site rest ih =>
    cases site with
    | fixed => exact ih
    | aligned labels => by_cases eq : labels row = labels col <;> simp [centerSign, eq] at ih ⊢ <;> grind

omit [DecidableEq Label] in
private theorem positiveScale (cs : List (Coordinate Label)) : 0 < blockScale (Scalar := R) cs := by
  induction cs with
  | nil => unfold blockScale; grind
  | cons site rest ih => cases site <;> simp only [blockScale] <;> grind

private theorem positiveWeight (cs : List (Coordinate Label)) (row col : Vertex) : 0 < edgeWeight (Scalar := R) cs row col := by
  induction cs with
  | nil => simp [edgeWeight]; grind
  | cons site rest ih =>
    cases site with
    | fixed => exact ih
    | aligned labels => by_cases eq : labels row = labels col <;> simp [edgeWeight, eq] at ih ⊢ <;> grind

private theorem pairNN (a b : Amplitude R) (sign : R) (hs : sign = 1 ∨ sign = -1) :
    0 ≤ normSq a + normSq b + 2*sign*dot a b := by
  have re : 0 ≤ (a.1+sign*b.1)^2 := OrderedRing.sq_nonneg
  have im : 0 ≤ (a.2+sign*b.2)^2 := OrderedRing.sq_nonneg
  unfold normSq dot; rcases hs with rfl|rfl <;> grind

private theorem lostCenter (matrix : Seven R) (ab ac bc : R)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1)
    (zero : matrix.a = (0,0) ∨ matrix.b = (0,0) ∨ matrix.c = (0,0)) :
    0 ≤ centerForm matrix.a matrix.b matrix.c ab ac bc := by
  rcases zero with h|h|h
  · have p := pairNN matrix.b matrix.c bc hbc
    rw [h]; unfold centerForm normSq dot at *; grind
  · have p := pairNN matrix.a matrix.c ac hac
    rw [h]; unfold centerForm normSq dot at *; grind
  · have p := pairNN matrix.a matrix.b ab hab
    rw [h]; unfold centerForm normSq dot at *; grind

private theorem edgesNN (matrix : Seven R) {k l n : R} (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    0 ≤ edges matrix k l n := by
  exact addNN (addNN (OrderedRing.mul_nonneg (by grind) (addNN (normNN _) (normNN _)))
    (OrderedRing.mul_nonneg (by grind) (normNN _))) (OrderedRing.mul_nonneg (by grind) (normNN _))

private theorem realPSD (aa bb cc ab ac bc p q r : R) (ha : 0 < aa)
    (hm : 0 < aa*bb-ab^2) (hd : 0 ≤ aa*bb*cc+2*ab*ac*bc-aa*bc^2-bb*ac^2-cc*ab^2) :
    0 ≤ aa*p^2+bb*q^2+cc*r^2+2*(ab*p*q+ac*p*r+bc*q*r) := by
  let minor := aa*bb-ab^2
  have one : 0 ≤ (aa*p+ab*q+ac*r)^2 := OrderedRing.sq_nonneg
  have two : 0 ≤ (minor*q+(aa*bc-ab*ac)*r)^2 := OrderedRing.sq_nonneg
  have t₁ := OrderedRing.mul_nonneg (show 0 ≤ minor by dsimp [minor]; grind) one
  have t₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ aa by grind) hd) (OrderedRing.sq_nonneg (a := r))
  apply nonnegOfProduct (OrderedRing.mul_pos ha hm)
  dsimp [minor] at *; grind

private theorem determinantBound (x w z : R) (hx : 0 < x) (hw : 0 < w) (hz : 0 ≤ z)
    (criterion : 4 ≤ x*w*(1+z)^2) : 4 ≤ x*w+x*z+w*z+x*w*z := by
  have hscale : 0 < 1+z := by grind
  have sPos := OrderedRing.mul_pos (show 0 < x+w by grind) hscale
  have sq := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := x-w)) (OrderedRing.sq_nonneg (a := 1+z))
  have sum : 4 ≤ (x+w)*(1+z) := by
    apply Classical.byContradiction; intro neg
    have bad := OrderedRing.mul_pos (show 0 < 4-(x+w)*(1+z) by grind) (show 0 < 4+(x+w)*(1+z) by grind)
    grind
  have excess := OrderedRing.mul_nonneg hz (show 0 ≤ (x+w)*(1+z)-4 by grind)
  have result := nonnegOfProduct hscale (value := x*w+x*z+w*z+x*w*z-4) (by grind)
  grind

private theorem centerPSD (matrix : Seven R) (ab ac bc x w z : R)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1)
    (hx : 0 < x) (hw : 0 < w) (hz : 0 ≤ z) (criterion : 4 ≤ x*w*(1+z)^2) :
    0 ≤ centerForm matrix.a matrix.b matrix.c ab ac bc + x*normSq matrix.a +
      w*normSq matrix.b + z*normSq matrix.c := by
  have total := determinantBound x w z hx hw hz criterion
  have base : 0 < (1+x)*(1+w)-ab^2 := by
    have both := OrderedRing.mul_pos hx hw
    rcases hab with rfl|rfl <;> grind
  have det : 0 ≤ (1+x)*(1+w)*(1+z)+2*ab*ac*bc-(1+x)*bc^2-(1+w)*ac^2-(1+z)*ab^2 := by
    rcases hab with rfl|rfl <;> rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl <;> grind
  have form := realPSD (1+x) (1+w) (1+z) ab ac bc
  have re := form matrix.a.1 matrix.b.1 matrix.c.1 (by grind) base det
  have im := form matrix.a.2 matrix.b.2 matrix.c.2 (by grind) base det
  unfold centerForm normSq dot; grind

def Threshold (k l n : R) : Prop := ∀ z : R, 0 ≤ z → 4*(l*n+k*z) ≤ k^2*(l*n)*(1+z)^2

private theorem eqCancel {factor left right : R} (hp : 0 < factor) (he : left*factor = right*factor) : left = right := by
  have inv := Field.mul_inv_cancel (show factor ≠ 0 by grind)
  calc
    left = (left*factor)*factor⁻¹ := by grind
    _ = (right*factor)*factor⁻¹ := by rw [he]
    _ = right := by grind

private theorem kernelNorms (matrix : Seven R) (p q r : Amplitude R) (h : IsNull matrix p q r) :
    normSq matrix.a * normSq p = normSq matrix.u * normSq q ∧
    normSq matrix.b * normSq q = normSq (plus (times matrix.reverseEdge p) (times matrix.v r)) ∧
    normSq matrix.w * normSq p = normSq matrix.c * normSq r := by
  have product (x y : Amplitude R) : normSq (times x y) = normSq x * normSq y := by
    unfold normSq times; grind
  have moved (x y : Amplitude R) (hz : plus x y = (0,0)) : normSq x = normSq y := by
    have re := congrArg Prod.fst hz; have im := congrArg Prod.snd hz
    dsimp [plus] at re im; unfold normSq; grind
  obtain ⟨one, two, three⟩ := h
  have middle : plus (times matrix.b q) (plus (times matrix.reverseEdge p) (times matrix.v r)) = (0,0) := by
    have re := congrArg Prod.fst two; have im := congrArg Prod.snd two
    apply Prod.ext <;> dsimp [plus] at re im ⊢ <;> grind
  exact ⟨by simpa only [product] using moved _ _ one, by simpa only [product] using moved _ _ middle,
    by simpa only [product] using moved _ _ three⟩

private theorem rowCauchy (t v p r : Amplitude R) (k l : R) :
    k*l*normSq (plus (times t p) (times v r)) ≤ (k*normSq t+l*normSq v)*(l*normSq p+k*normSq r) := by
  have re : 0 ≤ (k*(t.1*r.1+t.2*r.2)-l*(v.1*p.1+v.2*p.2))^2 := OrderedRing.sq_nonneg
  have im : 0 ≤ (k*(t.2*r.1-t.1*r.2)-l*(v.2*p.1-v.1*p.2))^2 := OrderedRing.sq_nonneg
  unfold normSq plus times; grind

private theorem zeroProduct {left right : Amplitude R} (prod : normSq left * normSq right = 0)
    (hr : right ≠ (0,0)) : left = (0,0) := by
  apply Classical.byContradiction; intro hl
  have bad := OrderedRing.mul_pos (normPos hl) (normPos hr); grind

private theorem liftedCriterion {k l n p q r x w z : R} (hk : 0 < k) (hl : 0 < l) (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (hz : 0 ≤ z) (hx : x*q=k*p)
    (hw : w*(l*p+k*r)=k*l*q) (hzr : z*p=n*r) (threshold : Threshold k l n) :
    4 ≤ x*w*(1+z)^2 := by
  have factor : 0 < l*n+k*z := by
    have a := OrderedRing.mul_pos hl hn; have b := OrderedRing.mul_nonneg (show 0 ≤ k by grind) hz; grind
  have transfer : (l*n+k*z)*p = n*(l*p+k*r) := by grind
  have rel : x*w*(l*n+k*z) = k^2*(l*n) := by
    apply eqCancel (OrderedRing.mul_pos hp hq)
    calc
      x*w*(l*n+k*z)*(p*q) = (x*q)*w*((l*n+k*z)*p) := by grind
      _ = (k*p)*(w*(l*p+k*r))*n := by rw [transfer, hx]; grind
      _ = _ := by rw [hw]; grind
  have crit := threshold z hz
  have positive : 0 ≤ (l*n+k*z)*(x*w*(1+z)^2-4) := by
    calc
      0 ≤ k^2*(l*n)*(1+z)^2-4*(l*n+k*z) := by grind
      _ = _ := by rw [← rel]; grind
  have result := nonnegOfProduct factor positive; grind

theorem nullvector_compensation (matrix : Seven R) (k l n ab ac bc : R)
    (hk : 0 < k) (hl : 0 < l) (hn : 0 < n)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1)
    (threshold : Threshold k l n) (rank : matrix.rankAtMostTwo) :
    0 ≤ centerForm matrix.a matrix.b matrix.c ab ac bc + edges matrix k l n := by
  obtain ⟨p, q, r, nz, kernel⟩ := rank
  obtain ⟨firstNorm, middleNorm, lastNorm⟩ := kernelNorms matrix p q r kernel
  have target (lost : matrix.a = (0,0) ∨ matrix.b = (0,0) ∨ matrix.c = (0,0)) :=
    addNN (lostCenter matrix ab ac bc hab hac hbc lost) (edgesNN matrix hk hl hn)
  by_cases pZero : p = (0,0)
  · subst p
    by_cases rZero : r = (0,0)
    · subst r
      have qNonzero : q ≠ (0,0) := by grind
      have middle : normSq matrix.b * normSq q = 0 := by
        rw [middleNorm]; unfold normSq plus times; grind
      exact target (Or.inr (Or.inl (zeroProduct middle qNonzero)))
    · have last : normSq matrix.c * normSq r = 0 := by
        rw [← lastNorm]; unfold normSq; grind
      exact target (Or.inr (Or.inr (zeroProduct last rZero)))
  by_cases qZero : q = (0,0)
  · subst q
    have first : normSq matrix.a * normSq p = 0 := by rw [firstNorm]; unfold normSq; grind
    exact target (Or.inl (zeroProduct first pZero))
  let pp := normSq p
  let qq := normSq q
  let rr := normSq r
  have hp : 0 < pp := normPos pZero
  have hq : 0 < qq := normPos qZero
  have hr : 0 ≤ rr := normNN r
  let denom := l*pp+k*rr
  have hd : 0 < denom := by
    have left := OrderedRing.mul_pos hl hp
    have right := OrderedRing.mul_nonneg (show 0 ≤ k by grind) hr
    dsimp [denom]; grind
  let x := k*pp/qq
  let w := k*l*qq/denom
  let z := n*rr/pp
  have ex : x*qq = k*pp := quotient _ _ hq
  have ew : w*denom = k*l*qq := quotient _ _ hd
  have ez : z*pp = n*rr := quotient _ _ hp
  have px : 0 < x := posOfFactor hq (by have a := OrderedRing.mul_pos hk hp; grind)
  have pw : 0 < w := posOfFactor hd (by have a := OrderedRing.mul_pos (OrderedRing.mul_pos hk hl) hq; grind)
  have pz : 0 ≤ z := nonnegOfProduct hp (by have a := OrderedRing.mul_nonneg (show 0 ≤ n by grind) hr; grind)
  have crit := liftedCriterion hk hl hn hp hq pz ex ew ez threshold
  have center := centerPSD matrix ab ac bc x w z hab hac hbc px pw pz crit
  change normSq matrix.a * pp = normSq matrix.u * qq at firstNorm
  change normSq matrix.w * pp = normSq matrix.c * rr at lastNorm
  have ce₁ : x*normSq matrix.a = k*normSq matrix.u := by
    apply eqCancel hq
    calc
      x*normSq matrix.a*qq = normSq matrix.a*(x*qq) := by grind
      _ = k*(normSq matrix.a*pp) := by rw [ex]; grind
      _ = _ := by rw [firstNorm]; grind
  have ce₃ : z*normSq matrix.c = n*normSq matrix.w := by
    apply eqCancel hp
    calc
      z*normSq matrix.c*pp = normSq matrix.c*(z*pp) := by grind
      _ = n*(normSq matrix.c*rr) := by rw [ez]; grind
      _ = _ := by rw [← lastNorm]; grind
  have row := rowCauchy matrix.reverseEdge matrix.v p r k l
  change k*l*normSq (plus (times matrix.reverseEdge p) (times matrix.v r)) ≤
      (k*normSq matrix.reverseEdge+l*normSq matrix.v)*denom at row
  change normSq matrix.b*qq = _ at middleNorm
  rw [← middleNorm] at row
  have lower : w*normSq matrix.b ≤ k*normSq matrix.reverseEdge+l*normSq matrix.v := by
    have signed : 0 ≤ denom*(k*normSq matrix.reverseEdge+l*normSq matrix.v-w*normSq matrix.b) := by
      calc
        0 ≤ (k*normSq matrix.reverseEdge+l*normSq matrix.v)*denom-(k*l*qq)*normSq matrix.b := by grind
        _ = _ := by rw [← ew]; grind
    have result := nonnegOfProduct hd signed; grind
  unfold edges; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem scaleEdges (matrix : Seven R) (rho a b c : R) :
    edges matrix (rho*a) (rho*b) (rho*c) = rho*edges matrix a b c := by unfold edges; grind

def OptimalRatio (cs : List (Coordinate Label)) (factor : R) : Prop :=
  (∀ matrix : Seven R, matrix.rankAtMostTwo → factor*energy cs matrix ≤ quadratic cs matrix.support) ∧
  ∃ matrix : Seven R, matrix.rankAtMostTwo ∧ 0 < energy cs matrix ∧ quadratic cs matrix.support = factor*energy cs matrix

theorem threshold_lower (cs : List (Coordinate Label)) (sep : Cycle.separated cs) (rho : R) (hr : 0 < rho)
    (threshold : Threshold (rho*edgeWeight cs first second) (rho*edgeWeight cs second third) (rho*edgeWeight cs third first))
    (matrix : Seven R) (rank : matrix.rankAtMostTwo) : (1-rho)*energy cs matrix ≤ quadratic cs matrix.support := by
  have comp := nullvector_compensation matrix _ _ _ _ _ _ (OrderedRing.mul_pos hr (positiveWeight cs first second))
    (OrderedRing.mul_pos hr (positiveWeight cs second third)) (OrderedRing.mul_pos hr (positiveWeight cs third first))
    (signUnit cs first second) (signUnit cs first third) (signUnit cs second third) threshold rank
  rw [scaleEdges] at comp
  have lifted := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := R) cs by have p := positiveScale (R := R) cs; grind) comp
  rw [seven_expansion cs matrix sep]; unfold energy; grind

private def axis (x : R) : Amplitude R := (x,0)

private theorem energyPositive (cs : List (Coordinate Label)) (matrix : Seven R) (nonzero : matrix.u ≠ (0,0)) :
    0 < energy cs matrix := by
  have base := normPos nonzero
  have extra := normNN matrix.reverseEdge
  have forward := OrderedRing.mul_pos (positiveWeight (R := R) cs first second)
    (show 0 < normSq matrix.u+normSq matrix.reverseEdge by grind)
  have middle := OrderedRing.mul_nonneg (show 0 ≤ edgeWeight (Scalar := R) cs second third by have p := positiveWeight (R := R) cs second third; grind) (normNN matrix.v)
  have last := OrderedRing.mul_nonneg (show 0 ≤ edgeWeight (Scalar := R) cs third first by have p := positiveWeight (R := R) cs third first; grind) (normNN matrix.w)
  exact OrderedRing.mul_pos (positiveScale cs) (show 0 < edges matrix _ _ _ by unfold edges; grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem paritySign (cs : List (Coordinate Label)) (odd : perimeter cs % 2 = 1) :
    centerSign (Scalar := R) cs first second * centerSign cs first third * centerSign cs second third = -1 := by
  have sign := sign_parity (Scalar := R) cs
  rw [if_neg (by omega)] at sign; exact sign

private def singleEdge : Seven R := ⟨⟨axis 0,axis 0,axis 0,axis 1,axis 0,axis 0⟩,axis 0⟩

theorem even_code_optimum (cs : List (Coordinate Label)) (sep : Cycle.separated cs)
    (even : perimeter cs % 2 = 0) : OptimalRatio cs (1 : R) := by
  refine ⟨?_, ⟨singleEdge, ?_, ?_, ?_⟩⟩
  · intro matrix _
    have sign := sign_parity (Scalar := R) cs
    rw [if_pos even] at sign; unfold signProduct at sign
    let ab := centerSign (Scalar := R) cs first second
    let ac := centerSign (Scalar := R) cs first third
    let bc := centerSign (Scalar := R) cs second third
    have hab : ab = 1 ∨ ab = -1 := signUnit cs first second
    have hac : ac = 1 ∨ ac = -1 := signUnit cs first third
    have hbc : bc = 1 ∨ bc = -1 := signUnit cs second third
    change ab*ac*bc=1 at sign
    have re : 0 ≤ (matrix.a.1+ab*matrix.b.1+ac*matrix.c.1)^2 := OrderedRing.sq_nonneg
    have im : 0 ≤ (matrix.a.2+ab*matrix.b.2+ac*matrix.c.2)^2 := OrderedRing.sq_nonneg
    have form : 0 ≤ centerForm matrix.a matrix.b matrix.c ab ac bc := by
      dsimp only [ab,ac,bc] at hab hac hbc sign re im ⊢
      unfold centerForm normSq dot
      rcases hab with hab|hab <;> rcases hac with hac|hac <;> rcases hbc with hbc|hbc <;>
        simp only [hab,hac,hbc] at sign re im ⊢ <;> grind
    have lift := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := R) cs by have p := positiveScale (R := R) cs; grind) form
    rw [seven_expansion cs matrix sep]
    change 1*energy cs matrix ≤ blockScale cs*centerForm matrix.a matrix.b matrix.c ab ac bc+energy cs matrix
    grind
  · refine ⟨axis 1,axis 0,axis 0,Or.inl (by simp [axis]; grind), ?_⟩
    unfold IsNull singleEdge axis times plus; grind
  · apply energyPositive; simp [singleEdge,axis]; grind
  · rw [seven_expansion cs _ sep]; unfold singleEdge centerForm axis normSq dot; grind

private def borderMatrix (ab ac : R) : Seven R :=
  ⟨⟨axis 1,axis (-ab),axis (-2*ac),axis 1,axis 0,axis 0⟩,axis (-ab)⟩

private theorem borderRank (ab ac : R) : (borderMatrix ab ac).rankAtMostTwo := by
  refine ⟨axis 1,axis (-1),axis 0,Or.inl (by simp [axis]; grind), ?_⟩
  unfold IsNull borderMatrix axis plus times; grind

private theorem equalityFromCompensation (cs : List (Coordinate Label)) (sep : Cycle.separated cs)
    (matrix : Seven R) (rho : R) (zero : centerForm matrix.a matrix.b matrix.c (centerSign cs first second)
        (centerSign cs first third) (centerSign cs second third) + edges matrix
        (rho*edgeWeight cs first second) (rho*edgeWeight cs second third) (rho*edgeWeight cs third first) = 0) :
    quadratic cs matrix.support = (1-rho)*energy cs matrix := by
  rw [scaleEdges] at zero
  rw [seven_expansion cs matrix sep]; unfold energy; grind

theorem odd_boundary_optimum (cs : List (Coordinate Label)) (sep : Cycle.separated cs)
    (odd : perimeter cs % 2 = 1) (rho : R) (hr : 0 < rho) (edge : rho*edgeWeight cs first second = 2)
    (wide : 1 ≤ (rho*edgeWeight cs second third)*(rho*edgeWeight cs third first)) : OptimalRatio cs (1-rho) := by
  have threshold : Threshold (rho*edgeWeight cs first second) (rho*edgeWeight cs second third) (rho*edgeWeight cs third first) := by
    rw [edge]; exact SevenThreshold.balanced_certificate wide
  let ab := centerSign (Scalar := R) cs first second
  let ac := centerSign (Scalar := R) cs first third
  let bc := centerSign (Scalar := R) cs second third
  have hab : ab = 1 ∨ ab = -1 := signUnit cs first second
  have hac : ac = 1 ∨ ac = -1 := signUnit cs first third
  have hbc : bc = 1 ∨ bc = -1 := signUnit cs second third
  have negative : ab*ac*bc = -1 := paritySign cs odd
  refine ⟨threshold_lower cs sep rho hr threshold, ⟨borderMatrix ab ac, borderRank ab ac, ?_, ?_⟩⟩
  · apply energyPositive; simp [borderMatrix,axis]; grind
  · apply equalityFromCompensation cs sep
    rw [edge]
    change centerForm _ _ _ ab ac bc + _ = 0
    unfold borderMatrix centerForm axis edges normSq dot
    rcases hab with hab|hab <;> rcases hac with hac|hac <;> rcases hbc with hbc|hbc <;> grind

private def interiorMatrix (ab ac k n product t q r : R) : Seven R :=
  ⟨⟨axis q,axis (-ab*q),axis (-ac*q*t),axis (-1),axis (ab*k*n*r),axis (ac*q*t*r)⟩,axis (ab*product)⟩

private theorem interiorRank (ab ac k n product t q r : R) (row : k*n*r^2=q^2-product) :
    (interiorMatrix ab ac k n product t q r).rankAtMostTwo := by
  refine ⟨axis 1,axis q,axis r,Or.inl (by simp [axis]; grind), ?_⟩
  unfold IsNull interiorMatrix axis plus times; grind

private theorem interiorEquality (ab ac bc k l n product t q r : R)
    (hab : ab=1 ∨ ab= -1) (hac : ac=1 ∨ ac= -1) (hbc : bc=1 ∨ bc= -1)
    (parity : ab*ac*bc = -1) (mult : product=l*n) (kt : t=k*product) (spec : t=1+product^2)
    (one : q^2*product=1) (row : k*n*r^2=q^2-product) :
    let m := interiorMatrix ab ac k n product t q r
    centerForm m.a m.b m.c ab ac bc + edges m k l n = 0 := by
  let m := interiorMatrix ab ac k n product t q r
  have cub : q^2*t=k := by rw [kt]; grind
  have last : t*(1+n*r^2)=2 := by
    calc
      t*(1+n*r^2)=t+product*(k*n*r^2) := by rw [kt]; grind
      _ = 2 := by rw [row, spec]; grind
  have first : k*(1+product^2)+l*(k*n*r)^2 = 2*k := by
    calc
      k*(1+product^2)+l*(k*n*r)^2 = k*(1+product^2+product*(k*n*r^2)) := by rw [mult]; grind
      _ = _ := by rw [row]; grind
  have center : centerForm m.a m.b m.c ab ac bc = q^2*t^2-4*q^2*t := by
    dsimp [m,interiorMatrix,centerForm,normSq,dot,axis]
    rcases hab with rfl|rfl <;> rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl <;> grind
  have cost : edges m k l n = 2*k+n*q^2*t^2*r^2 := by
    dsimp [m,interiorMatrix,edges,normSq,axis]
    rcases hab with rfl|rfl <;> rcases hac with rfl|rfl <;> grind
  change centerForm m.a m.b m.c ab ac bc+edges m k l n=0
  rw [center,cost]
  calc
    _ = (q^2*t)*(t*(1+n*r^2))-4*(q^2*t)+2*k := by grind
    _ = _ := by rw [last,cub]; grind

def HasSquareRoots (R : Type) [Field R] [LE R] : Prop := ∀ x : R, 0 ≤ x → ∃ q : R, q^2 = x

theorem odd_interior_optimum (cs : List (Coordinate Label)) (sep : Cycle.separated cs)
    (odd : perimeter cs % 2 = 1) (rho : R) (root : SevenThreshold.InteriorRoot
      (edgeWeight cs first second) (edgeWeight cs second third*edgeWeight cs third first) rho)
    (squareRoots : HasSquareRoots R) : OptimalRatio cs (1-rho) := by
  let k := rho*edgeWeight cs first second
  let l := rho*edgeWeight cs second third
  let n := rho*edgeWeight cs third first
  let product := l*n
  obtain ⟨positive, small, rootEq⟩ := root
  have scaled : product = (edgeWeight cs second third*edgeWeight cs third first)*rho^2 := by dsimp [product,l,n]; grind
  have hk : 0 < k := OrderedRing.mul_pos positive (positiveWeight cs first second)
  have hl : 0 < l := OrderedRing.mul_pos positive (positiveWeight cs second third)
  have hn : 0 < n := OrderedRing.mul_pos positive (positiveWeight cs third first)
  have hp : 0 < product := OrderedRing.mul_pos hl hn
  have cap : product < 1 := by rw [scaled]; exact small
  have rootScaled : k*product=1+product^2 := by rw [scaled]; dsimp [k]; grind
  have threshold : Threshold k l n := SevenThreshold.interior_certificate hp rootScaled
  have divPos : 0 < (1:R)/product := posOfFactor hp (by have id := quotient (1:R) product hp; grind)
  obtain ⟨q, hq⟩ := squareRoots _ (show 0 ≤ (1:R)/product by grind)
  have one : q^2*product=1 := by rw [hq]; exact quotient _ _ hp
  have remSign : 0 ≤ q^2-product := by
    have diff := OrderedRing.mul_pos (show 0 < 1-product by grind) (show 0 < 1+product by grind)
    exact nonnegOfProduct hp (by grind)
  have kn := OrderedRing.mul_pos hk hn
  have rad : 0 ≤ (q^2-product)/(k*n) := nonnegOfProduct kn (by have id := quotient (q^2-product) (k*n) kn; grind)
  obtain ⟨r, hr⟩ := squareRoots _ rad
  have row : k*n*r^2=q^2-product := by rw [hr]; have id := quotient (q^2-product) (k*n) kn; grind
  let ab := centerSign (Scalar := R) cs first second
  let ac := centerSign (Scalar := R) cs first third
  let bc := centerSign (Scalar := R) cs second third
  let t := k*product
  let m := interiorMatrix ab ac k n product t q r
  refine ⟨threshold_lower cs sep rho positive threshold, ⟨m, interiorRank _ _ _ _ _ _ _ _ row, ?_, ?_⟩⟩
  · apply energyPositive; simp [m,interiorMatrix,axis]; grind
  · apply equalityFromCompensation cs sep
    exact interiorEquality ab ac bc k l n product t q r (signUnit cs first second) (signUnit cs first third)
      (signUnit cs second third) (paritySign cs odd) rfl rfl rootScaled one row

theorem odd_code_optimum (cs : List (Coordinate Label)) (sep : Cycle.separated cs) (odd : perimeter cs % 2 = 1)
    (complete : SevenThreshold.OrderComplete R) (squareRoots : HasSquareRoots R) :
    let a := edgeWeight (Scalar := R) cs first second
    let product := edgeWeight (Scalar := R) cs second third * edgeWeight cs third first
    (a^2 ≤ 4*product → OptimalRatio cs (1-2/a)) ∧
    (4*product < a^2 → ∃ rho, SevenThreshold.InteriorRoot a product rho ∧ OptimalRatio cs (1-rho) ∧
      ∀ other, SevenThreshold.InteriorRoot a product other → other=rho) := by
  let a := edgeWeight (Scalar := R) cs first second
  let b := edgeWeight (Scalar := R) cs second third
  let c := edgeWeight (Scalar := R) cs third first
  have ha : 0 < a := positiveWeight cs first second
  have hb : 0 < b := positiveWeight cs second third
  have hc : 0 < c := positiveWeight cs third first
  have hp := OrderedRing.mul_pos hb hc
  constructor
  · intro wide
    let rho := 2/a
    have edge : rho*a=2 := quotient _ _ ha
    have pos : 0 < rho := posOfFactor ha (by grind)
    apply odd_boundary_optimum cs sep odd rho pos edge
    change a^2 ≤ 4*(b*c) at wide
    have lower : 0 ≤ a^2*((rho*b)*(rho*c)-1) := by
      calc
        0 ≤ 4*(b*c)-a^2 := by grind
        _ = (rho*a)^2*(b*c)-a^2 := by rw [edge]; grind
        _ = _ := by grind
    have aa := OrderedRing.mul_pos ha ha
    have res := nonnegOfProduct (show 0 < a^2 by grind) lower
    change 1 ≤ (rho*b)*(rho*c); grind
  · intro narrow
    obtain ⟨rho, root⟩ := SevenThreshold.interior_root_exists complete ha hp narrow
    exact ⟨rho,root,odd_interior_optimum cs sep odd rho root squareRoots,
      fun other otherRoot => SevenThreshold.interior_root_unique ha hp otherRoot root⟩

private theorem weightOne (cs : List (Coordinate Label)) (row col : Vertex) :
    1 ≤ edgeWeight (Scalar := R) cs row col := by
  induction cs with
  | nil => simp [edgeWeight]; grind
  | cons head rest ih =>
    cases head with
    | fixed => exact ih
    | aligned labels => by_cases eq : labels row=labels col <;> simp [edgeWeight,eq] at ih ⊢ <;> grind

private theorem weightTwo (cs : List (Coordinate Label)) (row col : Vertex) (sep : Separated cs row col) :
    2 ≤ edgeWeight (Scalar := R) cs row col := by
  obtain ⟨labels, inside, diff⟩ := sep
  induction cs with
  | nil => simp at inside
  | cons head rest ih =>
    rcases List.mem_cons.mp inside with eq|tail
    · subst head; have restBound := weightOne (R := R) rest row col; simp [edgeWeight,diff] at restBound ⊢; grind
    · have restBound := ih tail
      cases head with
      | fixed => exact restBound
      | aligned labels => by_cases eq : labels row = labels col <;> simp [edgeWeight, eq] at restBound ⊢ <;> grind

theorem seven_nonnegative (cs : List (Coordinate Label)) (sep : Cycle.separated cs)
    (matrix : Seven R) (rank : matrix.rankAtMostTwo) : 0 ≤ quadratic cs matrix.support := by
  have cert : Threshold (2:R) 2 2 := SevenThreshold.balanced_certificate (by grind)
  have lower := nullvector_compensation matrix 2 2 2 _ _ _ (by grind) (by grind) (by grind)
    (signUnit cs first second) (signUnit cs first third) (signUnit cs second third) cert rank
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ edgeWeight (Scalar := R) cs first second-2 by have z := weightTwo (R := R) cs _ _ sep.1; grind)
    (addNN (normNN matrix.u) (normNN matrix.reverseEdge))
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ edgeWeight (Scalar := R) cs second third-2 by have z := weightTwo (R := R) cs _ _ sep.2.1; grind) (normNN matrix.v)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ edgeWeight (Scalar := R) cs third first-2 by have z := weightTwo (R := R) cs _ _ sep.2.2; grind) (normNN matrix.w)
  have total : 0 ≤ centerForm matrix.a matrix.b matrix.c (centerSign cs first second)
      (centerSign cs first third) (centerSign cs second third) + edges matrix
      (edgeWeight cs first second) (edgeWeight cs second third) (edgeWeight cs third first) := by
    unfold edges at lower ⊢; grind
  have lifted := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := R) cs by have p := positiveScale (R := R) cs; grind) total
  rw [seven_expansion cs matrix sep]; unfold energy; grind

theorem one_copy_zero : ∃ matrix : Seven Rat, matrix.rankAtMostTwo ∧
    quadratic sharpCoordinates matrix.support = 0 ∧ energy sharpCoordinates matrix = 4 := by
  exact ⟨borderMatrix (-1) (-1),borderRank _ _,by decide +kernel,by decide +kernel⟩

end Frontiers.WernerSeven

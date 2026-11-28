import Lean

open Std Lean.Grind

namespace Frontiers.Quantum

inductive Vertex | first | second | third deriving DecidableEq

inductive Coordinate (Label : Type) where
  | aligned (labels : Vertex → Label)
  | fixed (row column : Label) (different : row ≠ column)

abbrev Cell := Vertex × Vertex
abbrev Amplitude (Scalar : Type) := Scalar × Scalar

variable {Label Scalar : Type} [DecidableEq Label] [CommRing Scalar]

def site : Coordinate Label → Cell → Label × Label
  | .aligned labels, (row, column) => (labels row, labels column)
  | .fixed row column _, _ => (row, column)

def localEntry (left right : Label × Label) : Scalar :=
  (if left = right then 2 else 0) -
  (if left.1 = left.2 ∧ right.1 = right.2 then 1 else 0)

def entry (coordinates : List (Coordinate Label)) (left right : Cell) : Scalar :=
  coordinates.foldr (fun coord rest => localEntry (site coord left) (site coord right) * rest) 1

def blockScale : List (Coordinate Label) → Scalar
  | [] => 1
  | .aligned _ :: rest => blockScale rest
  | .fixed _ _ _ :: rest => 2 * blockScale rest

def edgeWeight (coordinates : List (Coordinate Label)) (row column : Vertex) : Scalar :=
  coordinates.foldr (fun coord rest => match coord with
    | .aligned labels => (if labels row = labels column then 1 else 2) * rest
    | .fixed _ _ _ => rest) 1

def centerSign (coordinates : List (Coordinate Label)) (row column : Vertex) : Scalar :=
  coordinates.foldr (fun coord rest => match coord with
    | .aligned labels => (if labels row = labels column then 1 else -1) * rest
    | .fixed _ _ _ => rest) 1

def Separated (coordinates : List (Coordinate Label)) (row column : Vertex) : Prop :=
  ∃ labels, Coordinate.aligned labels ∈ coordinates ∧ labels row ≠ labels column

theorem entry_symmetric (coordinates : List (Coordinate Label)) (left right : Cell) :
    entry (Scalar := Scalar) coordinates left right = entry coordinates right left := by
  induction coordinates with
  | nil => rfl
  | cons coord rest ih =>
    have h : localEntry (Scalar := Scalar) (site coord left) (site coord right) =
        localEntry (site coord right) (site coord left) := by unfold localEntry; grind
    simp only [entry, List.foldr_cons] at ih ⊢
    rw [h, ih]

theorem center_entry (coordinates : List (Coordinate Label)) (row column : Vertex) :
    entry (Scalar := Scalar) coordinates (row,row) (column,column) =
      blockScale coordinates * centerSign coordinates row column := by
  induction coordinates with
  | nil => simp [entry, blockScale, centerSign]; grind
  | cons coord rest ih =>
    cases coord with
    | aligned labels =>
      by_cases equal : labels row = labels column <;>
        simp [entry, centerSign, List.foldr_cons, blockScale, localEntry, site, equal] at ih ⊢ <;> grind
    | fixed row' column' different =>
      simp [entry, centerSign, List.foldr_cons, blockScale, localEntry, site, different] at ih ⊢; grind

theorem edge_entry (coordinates : List (Coordinate Label)) (row column : Vertex) :
    entry (Scalar := Scalar) coordinates (row,column) (row,column) =
      blockScale coordinates * edgeWeight coordinates row column := by
  induction coordinates with
  | nil => simp [entry, blockScale, edgeWeight]; grind
  | cons coord rest ih =>
    cases coord with
    | aligned labels =>
      by_cases equal : labels row = labels column <;>
        simp [entry, edgeWeight, List.foldr_cons, blockScale, localEntry, site, equal] at ih ⊢ <;> grind
    | fixed row' column' different =>
      simp [entry, edgeWeight, List.foldr_cons, blockScale, localEntry, site, different] at ih ⊢; grind

private theorem center_self (coordinates : List (Coordinate Label)) (row : Vertex) :
    entry (Scalar := Scalar) coordinates (row,row) (row,row) = blockScale coordinates := by
  rw [center_entry]
  have one : centerSign (Scalar := Scalar) coordinates row row = 1 := by
    induction coordinates with
    | nil => rfl
    | cons coord rest smaller => cases coord <;> simp [centerSign] at smaller ⊢ <;> grind
  rw [one]; grind

private theorem entry_zero_at {coordinates : List (Coordinate Label)} {coord : Coordinate Label}
    (member : coord ∈ coordinates) (left right : Cell)
    (zero : localEntry (Scalar := Scalar) (site coord left) (site coord right) = 0) :
    entry (Scalar := Scalar) coordinates left right = 0 := by
  induction coordinates with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with equal | tail
    · subst head; simp only [entry, List.foldr_cons]; rw [zero]; grind
    · have hz := ih tail; simp only [entry, List.foldr_cons] at hz ⊢; rw [hz]; grind

theorem center_edge_zero (coordinates : List (Coordinate Label)) (center row column : Vertex)
    (different : Separated coordinates row column) :
    entry (Scalar := Scalar) coordinates (center,center) (row,column) = 0 := by
  obtain ⟨labels, member, unequal⟩ := different
  apply entry_zero_at member
  unfold localEntry
  simp only [site, Prod.mk.injEq]; grind

theorem adjacent_edges_zero (coordinates : List (Coordinate Label)) (row middle column : Vertex)
    (different : Separated coordinates row middle) :
    entry (Scalar := Scalar) coordinates (row,middle) (middle,column) = 0 := by
  obtain ⟨labels, member, unequal⟩ := different
  apply entry_zero_at member
  unfold localEntry
  simp only [site, Prod.mk.injEq]; grind

def normSq (value : Amplitude Scalar) := value.1 ^ 2 + value.2 ^ 2
def dot (left right : Amplitude Scalar) := left.1 * right.1 + left.2 * right.2
def times (left right : Amplitude Scalar) : Amplitude Scalar :=
  (left.1 * right.1 - left.2 * right.2, left.1 * right.2 + left.2 * right.1)
def opposite (value : Amplitude Scalar) : Amplitude Scalar := (-value.1, -value.2)

def quadratic (coordinates : List (Coordinate Label)) : List (Cell × Amplitude Scalar) → Scalar
  | [] => 0
  | (position, amplitude) :: rest =>
    entry coordinates position position * normSq amplitude +
      2 * (rest.map (fun other => entry coordinates position other.1 * dot amplitude other.2)).sum +
      quadratic coordinates rest

structure Cycle (Scalar : Type) where
  a : Amplitude Scalar
  b : Amplitude Scalar
  c : Amplitude Scalar
  u : Amplitude Scalar
  v : Amplitude Scalar
  w : Amplitude Scalar

open Vertex

def Cycle.support (cycle : Cycle Scalar) : List (Cell × Amplitude Scalar) :=
  [((first,first),cycle.a), ((second,second),cycle.b), ((third,third),cycle.c),
   ((first,second),cycle.u), ((second,third),cycle.v), ((third,first),cycle.w)]

def Cycle.singular (cycle : Cycle Scalar) : Prop :=
  times (times cycle.a cycle.b) cycle.c = opposite (times (times cycle.u cycle.v) cycle.w)

def centerForm (left middle right : Amplitude Scalar) (lm lr mr : Scalar) :=
  normSq left + normSq middle + normSq right +
    2 * (lm * dot left middle + lr * dot left right + mr * dot middle right)

def cycleEdges (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar) :=
  edgeWeight coordinates first second * normSq cycle.u +
  edgeWeight coordinates second third * normSq cycle.v +
  edgeWeight coordinates third first * normSq cycle.w

def Cycle.separated (coordinates : List (Coordinate Label)) : Prop :=
  Separated coordinates first second ∧ Separated coordinates second third ∧ Separated coordinates third first

theorem cycle_expansion (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (different : Cycle.separated coordinates) :
    quadratic coordinates cycle.support = blockScale coordinates *
      (centerForm cycle.a cycle.b cycle.c (centerSign coordinates first second)
        (centerSign coordinates first third) (centerSign coordinates second third) + cycleEdges coordinates cycle) := by
  obtain ⟨hab, hbc, hca⟩ := different
  have hac := adjacent_edges_zero (Scalar := Scalar) coordinates third first second hca
  rw [entry_symmetric] at hac
  simp only [quadratic, Cycle.support, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    center_self, center_edge_zero _ _ _ _ hab, center_edge_zero _ _ _ _ hbc, center_edge_zero _ _ _ _ hca,
    adjacent_edges_zero _ _ _ _ hab, adjacent_edges_zero _ _ _ _ hbc, hac, center_entry, edge_entry,
    centerForm, cycleEdges]
  grind

variable [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar]

private theorem nn_add {left right : Scalar} (hl : 0 ≤ left) (hr : 0 ≤ right) : 0 ≤ left + right := by
  have h := OrderedAdd.add_le_add hl hr; grind

private theorem nn_pow {value : Scalar} (h : 0 ≤ value) (degree : Nat) : 0 ≤ value ^ degree := by
  induction degree with
  | zero => rw [Semiring.pow_zero]; grind
  | succ degree ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

private theorem norm_nn (value : Amplitude Scalar) : 0 ≤ normSq value :=
  nn_add OrderedRing.sq_nonneg OrderedRing.sq_nonneg

omit [DecidableEq Label] in
private theorem scale_pos (coordinates : List (Coordinate Label)) : 0 < blockScale (Scalar := Scalar) coordinates := by
  induction coordinates with
  | nil => unfold blockScale; grind
  | cons coord rest ih => cases coord <;> simp only [blockScale] <;> grind

omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar] in
private theorem center_sign_unit (coordinates : List (Coordinate Label)) (row column : Vertex) :
    centerSign (Scalar := Scalar) coordinates row column = 1 ∨ centerSign (Scalar := Scalar) coordinates row column = -1 := by
  induction coordinates with
  | nil => exact Or.inl rfl
  | cons coord rest ih =>
    cases coord with
    | aligned labels => by_cases equal : labels row = labels column <;> simp [centerSign, equal] at ih ⊢ <;> grind
    | fixed => exact ih

private theorem weight_one (coordinates : List (Coordinate Label)) (row column : Vertex) :
    1 ≤ edgeWeight (Scalar := Scalar) coordinates row column := by
  induction coordinates with
  | nil => simp [edgeWeight]; grind
  | cons coord rest ih =>
    cases coord with
    | aligned labels => by_cases equal : labels row = labels column <;> simp [edgeWeight, equal] at ih ⊢ <;> grind
    | fixed => exact ih

private theorem weight_two (coordinates : List (Coordinate Label)) (row column : Vertex)
    (different : Separated coordinates row column) : 2 ≤ edgeWeight (Scalar := Scalar) coordinates row column := by
  obtain ⟨labels, member, unequal⟩ := different
  induction coordinates with
  | nil => simp at member
  | cons coord rest ih =>
    rcases List.mem_cons.mp member with equal | tail
    · subst coord; have bound := weight_one (Scalar := Scalar) rest row column
      simp [edgeWeight, unequal] at bound ⊢; grind
    · have bound := ih tail
      cases coord with
      | aligned head => by_cases same : head row = head column <;> simp [edgeWeight, same] at bound ⊢ <;> grind
      | fixed => exact bound

private theorem cancel_positive {factor value : Scalar} (pos : 0 < factor)
    (bound : 0 ≤ factor * value) : 0 ≤ value := by
  apply Classical.byContradiction
  intro negative
  have oppositePos : 0 < -value := by grind
  have product := OrderedRing.mul_pos pos oppositePos
  grind

private theorem amgm_at_minimum (base rise other : Scalar)
    (hb : 0 ≤ base) (hr : 0 ≤ rise) (ho : 0 ≤ other) :
    27 * (base + rise) * base * (base + other) ≤ (3 * base + rise + other) ^ 3 := by
  have hc := nn_pow (nn_add hr ho) 3
  have h₁ : 0 ≤ (rise - other) ^ 2 := OrderedRing.sq_nonneg
  have h₂ := OrderedRing.mul_nonneg hr ho
  have h₃ := OrderedRing.mul_nonneg hb (nn_add h₁ h₂)
  grind

private theorem amgm_cube (left middle right : Scalar)
    (hl : 0 ≤ left) (hm : 0 ≤ middle) (hr : 0 ≤ right) :
    27 * left * middle * right ≤ (left + middle + right) ^ 3 := by
  by_cases h : middle ≤ left
  · by_cases k : middle ≤ right
    · have bound := amgm_at_minimum middle (left-middle) (right-middle) hm (by grind) (by grind)
      grind
    · have bound := amgm_at_minimum right (left-right) (middle-right) hr (by grind) (by grind)
      grind
  · by_cases k : left ≤ right
    · have bound := amgm_at_minimum left (middle-left) (right-left) hl (by grind) (by grind)
      grind
    · have bound := amgm_at_minimum right (left-right) (middle-right) hr (by grind) (by grind)
      grind

private theorem cube_reflects {left right : Scalar} (hr : 0 < right)
    (hl : 0 ≤ left) (bound : right ^ 3 ≤ left ^ 3) : right ≤ left := by
  apply Classical.byContradiction
  intro contrary
  have delta : 0 < right - left := by grind
  have r2 : 0 < right * right := OrderedRing.mul_pos hr hr
  have both := OrderedRing.mul_nonneg hl (show 0 ≤ right by grind)
  have l2 : 0 ≤ left ^ 2 := OrderedRing.sq_nonneg
  have sumPos : 0 < right^2 + right*left + left^2 := by grind
  have product := OrderedRing.mul_pos delta sumPos
  grind

private theorem pair_sum (scale left middle right : Scalar) (hs : 0 < scale)
    (hl : 0 ≤ left) (hm : 0 ≤ middle) (hr : 0 ≤ right)
    (product : left * middle * right = scale ^ 3) :
    3 * scale ^ 2 ≤ left * middle + left * right + middle * right := by
  have h₁ := OrderedRing.mul_nonneg hl hm
  have h₂ := OrderedRing.mul_nonneg hl hr
  have h₃ := OrderedRing.mul_nonneg hm hr
  have mean := amgm_cube _ _ _ h₁ h₂ h₃
  have hs2 := OrderedRing.mul_pos hs hs
  apply cube_reflects (by grind) (nn_add (nn_add h₁ h₂) h₃)
  calc
    (3 * scale ^ 2) ^ 3 = 27 * (scale ^ 3) ^ 2 := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    _ = 27 * (left * middle * right) ^ 2 := by rw [product]
    _ = 27 * (left*middle) * (left*right) * (middle*right) := by grind
    _ ≤ _ := mean

private def realForm (aa bb cc ab ac bc x y z : Scalar) :=
  aa*x^2 + bb*y^2 + cc*z^2 + 2*(ab*x*y + ac*x*z + bc*y*z)

private theorem realForm_psd (aa bb cc ab ac bc x y z : Scalar)
    (firstPos : 0 < aa) (secondPos : 0 < aa*bb-ab^2)
    (det : 0 ≤ aa*bb*cc + 2*ab*ac*bc - aa*bc^2 - bb*ac^2 - cc*ab^2) :
    0 ≤ realForm aa bb cc ab ac bc x y z := by
  let minor := aa*bb-ab^2
  have sq₁ : 0 ≤ (aa*x+ab*y+ac*z)^2 := OrderedRing.sq_nonneg
  have sq₂ : 0 ≤ (minor*y+(aa*bc-ab*ac)*z)^2 := OrderedRing.sq_nonneg
  have sq₃ : 0 ≤ z^2 := OrderedRing.sq_nonneg
  have t₁ := OrderedRing.mul_nonneg (show 0 ≤ minor by dsimp [minor]; grind) sq₁
  have t₃ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ aa by grind) det) sq₃
  apply cancel_positive (OrderedRing.mul_pos firstPos secondPos)
  unfold realForm
  dsimp [minor] at *
  grind

private theorem normalized_psd (scale left middle right ab ac bc x y z : Scalar) (hs : 0 < scale)
    (hl : 0 < left) (hm : 0 ≤ middle) (hr : 0 ≤ right)
    (product : left*middle*right = scale^3)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1) :
    0 ≤ realForm (scale+left) (scale+middle) (scale+right) (scale*ab) (scale*ac) (scale*bc) x y z := by
  have hln : 0 ≤ left := by grind
  have hsn : 0 ≤ scale := by grind
  have h₁ := OrderedRing.mul_pos hs hl
  have h₂ := OrderedRing.mul_nonneg hsn hm
  have h₃ := OrderedRing.mul_nonneg hln hm
  have pairs := pair_sum scale left middle right hs hln hm hr product
  have compensation := OrderedRing.mul_nonneg hsn (show 0 ≤ left*middle+left*right+middle*right-3*scale^2 by grind)
  have cube := nn_pow hsn 3
  apply realForm_psd
  · grind
  · rcases hab with rfl | rfl <;> grind
  · rcases hab with rfl | rfl <;> rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl <;> grind

omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar] in
private theorem norm_mul (left right : Amplitude Scalar) :
    normSq (times left right) = normSq left * normSq right := by
  unfold normSq times; grind

omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar] in
theorem singular_norm_product (cycle : Cycle Scalar) (singular : cycle.singular) :
    normSq cycle.a * normSq cycle.b * normSq cycle.c = normSq cycle.u * normSq cycle.v * normSq cycle.w := by
  have applyNorm := congrArg (normSq (Scalar := Scalar)) singular
  have negNorm (value : Amplitude Scalar) : normSq (opposite value) = normSq value := by
    unfold normSq opposite; grind
  simpa only [negNorm, norm_mul] using applyNorm

private theorem zero_amplitude {value : Amplitude Scalar} (zero : normSq value = 0) : value = (0,0) := by
  have squareImplies (x : Scalar) (h : x ^ 2 ≤ 0) : x = 0 := by
    by_cases pos : 0 < x
    · have bound := OrderedRing.mul_pos pos pos; grind
    · by_cases neg : x < 0
      · have h₁ : 0 < -x := by grind
        have bound := OrderedRing.mul_pos h₁ h₁; grind
      · grind
  have h₁ : 0 ≤ value.1 ^ 2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ value.2 ^ 2 := OrderedRing.sq_nonneg
  unfold normSq at zero
  exact Prod.ext (squareImplies _ (by grind)) (squareImplies _ (by grind))

private theorem two_centers (left right : Amplitude Scalar) (sign : Scalar)
    (unit : sign = 1 ∨ sign = -1) : 0 ≤ normSq left + normSq right + 2*sign*dot left right := by
  have h₁ : 0 ≤ (left.1 + sign*right.1) ^ 2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (left.2 + sign*right.2) ^ 2 := OrderedRing.sq_nonneg
  unfold normSq dot
  rcases unit with rfl | rfl <;> grind

private theorem positive_center_compensation (a b c : Amplitude Scalar) (u v w ab ac bc : Scalar)
    (ha : 0 < normSq a) (hb : 0 < normSq b) (hc : 0 < normSq c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (products : normSq a * normSq b * normSq c = u*v*w)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1) :
    0 ≤ centerForm a b c ab ac bc + u + v + w := by
  let scale := normSq a * normSq b * normSq c
  let left := u * normSq b * normSq c
  let middle := v * normSq a * normSq c
  let right := w * normSq a * normSq b
  have hs : 0 < scale := OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hc
  have uPos : 0 < u := by
    by_cases pos : 0 < u
    · exact pos
    · have zero : u = 0 := by grind
      rw [zero] at products; dsimp [scale] at hs; grind
  have hl : 0 < left := OrderedRing.mul_pos (OrderedRing.mul_pos uPos hb) hc
  have hm : 0 ≤ middle := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hv (norm_nn a)) (norm_nn c)
  have hr : 0 ≤ right := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hw (norm_nn a)) (norm_nn b)
  have product : left*middle*right = scale^3 := by
    calc
      left*middle*right = (u*v*w)*scale^2 := by dsimp [left, middle, right, scale]; grind
      _ = scale*scale^2 := by rw [← products]
      _ = _ := by grind
  have realBound := normalized_psd scale left middle right ab ac bc a.1 b.1 c.1 hs hl hm hr product hab hac hbc
  have imagBound := normalized_psd scale left middle right ab ac bc a.2 b.2 c.2 hs hl hm hr product hab hac hbc
  apply cancel_positive hs
  calc
    0 ≤ _ := nn_add realBound imagBound
    _ = scale * centerForm a b c ab ac bc + left * normSq a + middle * normSq b + right * normSq c := by
      unfold realForm centerForm normSq dot; grind
    _ = _ := by dsimp [left, middle, right, scale]; grind

private theorem mass_compensation (cycle : Cycle Scalar) (u v w : Scalar)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (products : normSq cycle.a * normSq cycle.b * normSq cycle.c = u*v*w)
    (ab ac bc : Scalar)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1) :
    0 ≤ centerForm cycle.a cycle.b cycle.c ab ac bc + u + v + w := by
  by_cases az : normSq cycle.a = 0
  · have bound := two_centers cycle.b cycle.c bc hbc
    rw [zero_amplitude az]; unfold centerForm dot normSq at *; grind
  by_cases bz : normSq cycle.b = 0
  · have bound := two_centers cycle.a cycle.c ac hac
    rw [zero_amplitude bz]; unfold centerForm dot normSq at *; grind
  by_cases cz : normSq cycle.c = 0
  · have bound := two_centers cycle.a cycle.b ab hab
    rw [zero_amplitude cz]; unfold centerForm dot normSq at *; grind
  have a := norm_nn cycle.a
  have b := norm_nn cycle.b
  have c := norm_nn cycle.c
  exact positive_center_compensation _ _ _ _ _ _ _ _ _ (by grind) (by grind) (by grind) hu hv hw products hab hac hbc

theorem center_compensation (cycle : Cycle Scalar) (singular : cycle.singular) (ab ac bc : Scalar)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1) :
    0 ≤ centerForm cycle.a cycle.b cycle.c ab ac bc + normSq cycle.u + normSq cycle.v + normSq cycle.w :=
  mass_compensation cycle _ _ _ (norm_nn cycle.u) (norm_nn cycle.v) (norm_nn cycle.w)
    (singular_norm_product cycle singular) ab ac bc hab hac hbc

def Cycle.crossMass (cycle : Cycle Scalar) := normSq cycle.u + normSq cycle.v + normSq cycle.w

theorem cycle_edge_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (singular : cycle.singular) :
    blockScale coordinates * (cycleEdges coordinates cycle - cycle.crossMass) ≤ quadratic coordinates cycle.support := by
  rw [cycle_expansion coordinates cycle separated]
  have center := center_compensation cycle singular _ _ _ (center_sign_unit coordinates first second)
    (center_sign_unit coordinates first third) (center_sign_unit coordinates second third)
  have scale := scale_pos (Scalar := Scalar) coordinates
  have bound := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := Scalar) coordinates by grind) center
  unfold Cycle.crossMass; grind

theorem cycle_half_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (singular : cycle.singular) :
    blockScale coordinates * cycleEdges coordinates cycle ≤ 2 * quadratic coordinates cycle.support := by
  have strong := cycle_edge_gap coordinates cycle separated singular
  obtain ⟨h₁, h₂, h₃⟩ := separated
  have margin (row col : Vertex) (ampl : Amplitude Scalar) (sep : Separated coordinates row col) :
      0 ≤ (edgeWeight (Scalar := Scalar) coordinates row col - 2) * normSq ampl := by
    have bound := weight_two (Scalar := Scalar) coordinates row col sep
    exact OrderedRing.mul_nonneg (by grind) (norm_nn ampl)
  have u := margin first second cycle.u h₁
  have v := margin second third cycle.v h₂
  have w := margin third first cycle.w h₃
  have scale := scale_pos (Scalar := Scalar) coordinates
  have bound := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := Scalar) coordinates by grind) (nn_add (nn_add u v) w)
  unfold cycleEdges Cycle.crossMass at *; grind

def plus (left right : Amplitude Scalar) : Amplitude Scalar := (left.1+right.1, left.2+right.2)

def Cycle.coefficient (cycle : Cycle Scalar) : Vertex → Vertex → Amplitude Scalar
  | .first, .first => cycle.a
  | .second, .second => cycle.b
  | .third, .third => cycle.c
  | .first, .second => cycle.u
  | .second, .third => cycle.v
  | .third, .first => cycle.w
  | _, _ => (0,0)

def Cycle.rankAtMostTwo (cycle : Cycle Scalar) : Prop :=
  ∃ leftOne leftTwo rightOne rightTwo : Vertex → Amplitude Scalar, ∀ row column,
    cycle.coefficient row column = plus (times (leftOne row) (rightOne column)) (times (leftTwo row) (rightTwo column))

section Rank
omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar]

private theorem triple_minor {Elem : Type} (matrix : Vertex → Vertex → Elem) (add mul : Elem → Elem → Elem)
    [Std.Associative add] [Std.Commutative add] [Std.Associative mul] [Std.Commutative mul]
    (rightDist : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (leftDist : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (lowRank : ∃ l₁ l₂ r₁ r₂ : Vertex → Elem, ∀ row col,
        matrix row col = add (mul (l₁ row) (r₁ col)) (mul (l₂ row) (r₂ col))) :
    add (add (mul (mul (matrix first first) (matrix second second)) (matrix third third))
             (mul (mul (matrix first second) (matrix second third)) (matrix third first)))
        (mul (mul (matrix first third) (matrix second first)) (matrix third second)) =
    add (add (mul (mul (matrix first second) (matrix second first)) (matrix third third))
             (mul (mul (matrix first first) (matrix second third)) (matrix third second)))
        (mul (mul (matrix first third) (matrix second second)) (matrix third first)) := by
  obtain ⟨_, _, _, _, fact⟩ := lowRank
  simp only [fact, leftDist, rightDist]
  ac_rfl

private theorem plus_assoc (a b c : Amplitude Scalar) : plus (plus a b) c = plus a (plus b c) := by
  apply Prod.ext <;> dsimp [plus] <;> grind
private theorem plus_comm (a b : Amplitude Scalar) : plus a b = plus b a := by
  apply Prod.ext <;> dsimp [plus] <;> grind
private theorem times_assoc (a b c : Amplitude Scalar) : times (times a b) c = times a (times b c) := by
  apply Prod.ext <;> dsimp [times] <;> grind
private theorem times_comm (a b : Amplitude Scalar) : times a b = times b a := by
  apply Prod.ext <;> dsimp [times] <;> grind
private theorem times_plus (a b c : Amplitude Scalar) : times a (plus b c) = plus (times a b) (times a c) := by
  apply Prod.ext <;> dsimp [plus, times] <;> grind
private theorem plus_times (a b c : Amplitude Scalar) : times (plus a b) c = plus (times a c) (times b c) := by
  rw [times_comm, times_plus, times_comm c a, times_comm c b]

local instance : Std.Associative (@plus Scalar _) := ⟨plus_assoc⟩
local instance : Std.Commutative (@plus Scalar _) := ⟨plus_comm⟩
local instance : Std.Associative (@times Scalar _) := ⟨times_assoc⟩
local instance : Std.Commutative (@times Scalar _) := ⟨times_comm⟩

theorem rank_two_singular (cycle : Cycle Scalar) (lowRank : cycle.rankAtMostTwo) : cycle.singular := by
  have minor := triple_minor cycle.coefficient plus times times_plus plus_times lowRank
  have re := congrArg Prod.fst minor
  have im := congrArg Prod.snd minor
  unfold Cycle.singular
  apply Prod.ext <;> dsimp [Cycle.coefficient, plus, times, opposite] at * <;> grind

end Rank

theorem rank_two_edge_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (lowRank : cycle.rankAtMostTwo) :
    blockScale coordinates * (cycleEdges coordinates cycle - cycle.crossMass) ≤ quadratic coordinates cycle.support :=
  cycle_edge_gap coordinates cycle separated (rank_two_singular cycle lowRank)

theorem rank_two_half_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (lowRank : cycle.rankAtMostTwo) :
    blockScale coordinates * cycleEdges coordinates cycle ≤ 2 * quadratic coordinates cycle.support :=
  cycle_half_gap coordinates cycle separated (rank_two_singular cycle lowRank)

def sharpCoordinates : List (Coordinate Vertex) := [.aligned id]
def sharpCycle : Cycle Int := ⟨(1,0),(1,0),(1,0),(1,0),(1,0),(-1,0)⟩

private def sharpFirst (index : Vertex) : Amplitude Int :=
  match index with | .first => (1,0) | .second => (0,0) | .third => (-1,0)
private def sharpSecond (index : Vertex) : Amplitude Int :=
  match index with | .first => (1,0) | .second => (1,0) | .third => (0,0)
private def sharpColumn (index : Vertex) : Amplitude Int :=
  match index with | .first => (0,0) | .second => (1,0) | .third => (1,0)

theorem half_gap_sharp : Cycle.separated sharpCoordinates ∧ sharpCycle.rankAtMostTwo ∧
    quadratic sharpCoordinates sharpCycle.support = 3 ∧ blockScale sharpCoordinates * cycleEdges sharpCoordinates sharpCycle = 6 := by
  have member : Coordinate.aligned (id : Vertex → Vertex) ∈ sharpCoordinates := List.Mem.head _
  refine ⟨⟨⟨id, member, by decide⟩, ⟨id, member, by decide⟩, ⟨id, member, by decide⟩⟩, ?_, by decide, by decide⟩
  refine ⟨sharpFirst, sharpSecond, sharpFirst, sharpColumn, ?_⟩
  intro row col
  cases row <;> cases col <;> decide

def zeroCycle : Cycle Int := ⟨(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)⟩

theorem no_total_norm_gap : zeroCycle.rankAtMostTwo ∧ quadratic sharpCoordinates zeroCycle.support = 0 ∧
    normSq zeroCycle.a + normSq zeroCycle.b = 2 := by
  refine ⟨?_, by decide, by decide⟩
  let firstAxis : Vertex → Amplitude Int := fun index => if index = first then (1,0) else (0,0)
  let secondAxis : Vertex → Amplitude Int := fun index => if index = second then (1,0) else (0,0)
  refine ⟨firstAxis, secondAxis, firstAxis, secondAxis, ?_⟩
  intro row col
  cases row <;> cases col <;> decide

def distance (coordinates : List (Coordinate Label)) (row column : Vertex) : Nat :=
  coordinates.foldr (fun coord count => match coord with
    | .aligned labels => (if labels row = labels column then 0 else 1) + count
    | .fixed _ _ _ => count) 0

section Distance
omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar]

theorem entry_parameters (coordinates : List (Coordinate Label)) (row column : Vertex) :
    edgeWeight (Scalar := Scalar) coordinates row column = 2 ^ (distance coordinates row column) ∧
    centerSign (Scalar := Scalar) coordinates row column = (-1) ^ (distance coordinates row column) := by
  induction coordinates with
  | nil => simp only [edgeWeight, centerSign, distance, List.foldr_nil, Semiring.pow_zero, and_self]
  | cons coord rest ih =>
    cases coord with
    | fixed => exact ih
    | aligned labels =>
      change (if labels row = labels column then 1 else 2) * edgeWeight rest row column =
        (2 : Scalar) ^ ((if labels row = labels column then 0 else 1) + distance rest row column) ∧
        (if labels row = labels column then 1 else -1) * centerSign rest row column =
        (-1 : Scalar) ^ ((if labels row = labels column then 0 else 1) + distance rest row column)
      by_cases equal : labels row = labels column <;>
        simp [equal, Nat.add_comm 1, Semiring.pow_succ, ih.1, ih.2] <;> grind

theorem distance_symmetric (coordinates : List (Coordinate Label)) (row column : Vertex) :
    distance coordinates row column = distance coordinates column row := by
  induction coordinates with
  | nil => rfl
  | cons coord rest _ => cases coord <;> simp [distance, eq_comm]

end Distance

def signProduct (coordinates : List (Coordinate Label)) : Scalar :=
  centerSign coordinates first second * centerSign coordinates first third * centerSign coordinates second third

def edgeEnergy (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar) :=
  blockScale coordinates * cycleEdges coordinates cycle

def inverseMean (coordinates : List (Coordinate Label)) (ratio : Scalar) : Prop :=
  0 < ratio ∧ (ratio * edgeWeight coordinates first second) * (ratio * edgeWeight coordinates second third) *
    (ratio * edgeWeight coordinates third first) = 1

theorem geometric_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (lowRank : cycle.rankAtMostTwo) (ratio : Scalar)
    (root : inverseMean coordinates ratio) :
    (1-ratio) * edgeEnergy coordinates cycle ≤ quadratic coordinates cycle.support := by
  obtain ⟨pos, product⟩ := root
  let scale (row col : Vertex) : Scalar := ratio * edgeWeight coordinates row col
  have weight (row col : Vertex) : 0 ≤ scale row col := by
    have one := weight_one (Scalar := Scalar) coordinates row col
    exact OrderedRing.mul_nonneg (by grind) (by grind)
  let u := scale first second * normSq cycle.u
  let v := scale second third * normSq cycle.v
  let w := scale third first * normSq cycle.w
  have products : normSq cycle.a * normSq cycle.b * normSq cycle.c = u*v*w := by
    rw [singular_norm_product cycle (rank_two_singular cycle lowRank)]
    calc
      _ = 1*(normSq cycle.u * normSq cycle.v * normSq cycle.w) := by grind
      _ = _ := by
        conv => lhs; rw [← product]
        dsimp [u, v, w, scale]; grind
  have bound := mass_compensation cycle u v w (OrderedRing.mul_nonneg (weight _ _) (norm_nn _))
    (OrderedRing.mul_nonneg (weight _ _) (norm_nn _)) (OrderedRing.mul_nonneg (weight _ _) (norm_nn _))
    products _ _ _ (center_sign_unit coordinates first second) (center_sign_unit coordinates first third) (center_sign_unit coordinates second third)
  have scalePos := scale_pos (Scalar := Scalar) coordinates
  have multiplied := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := Scalar) coordinates by grind) bound
  rw [cycle_expansion coordinates cycle separated]
  dsimp [u, v, w, scale, edgeEnergy, cycleEdges] at *; grind

private theorem balanced_form (a b c : Amplitude Scalar) (ab ac bc : Scalar)
    (hab : ab = 1 ∨ ab = -1) (hac : ac = 1 ∨ ac = -1) (hbc : bc = 1 ∨ bc = -1)
    (balanced : ab*ac*bc = 1) : 0 ≤ centerForm a b c ab ac bc := by
  have re : 0 ≤ (a.1 + ab*b.1 + ac*c.1)^2 := OrderedRing.sq_nonneg
  have im : 0 ≤ (a.2 + ab*b.2 + ac*c.2)^2 := OrderedRing.sq_nonneg
  unfold centerForm normSq dot
  rcases hab with rfl | rfl <;> rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl <;> grind

theorem balanced_gap (coordinates : List (Coordinate Label)) (cycle : Cycle Scalar)
    (separated : Cycle.separated coordinates) (balanced : signProduct (Scalar := Scalar) coordinates = 1) :
    edgeEnergy coordinates cycle ≤ quadratic coordinates cycle.support := by
  have center := balanced_form cycle.a cycle.b cycle.c _ _ _ (center_sign_unit coordinates first second)
    (center_sign_unit coordinates first third) (center_sign_unit coordinates second third) balanced
  have scale := scale_pos (Scalar := Scalar) coordinates
  have bound := OrderedRing.mul_nonneg (show 0 ≤ blockScale (Scalar := Scalar) coordinates by grind) center
  rw [cycle_expansion coordinates cycle separated]; unfold edgeEnergy; grind

private def axis (x : Scalar) : Amplitude Scalar := (x,0)
private def digits (a b c : Scalar) : Vertex → Amplitude Scalar
  | .first => axis a
  | .second => axis b
  | .third => axis c

private def balancedCycle : Cycle Scalar := ⟨axis 0,axis 0,axis 0,axis 1,axis 0,axis 0⟩

theorem balanced_attainment (coordinates : List (Coordinate Label)) (separated : Cycle.separated coordinates) :
    ∃ cycle : Cycle Scalar, cycle.rankAtMostTwo ∧ 0 < edgeEnergy coordinates cycle ∧
      quadratic coordinates cycle.support = edgeEnergy coordinates cycle := by
  refine ⟨balancedCycle, ?_, ?_, ?_⟩
  · refine ⟨digits 1 0 0, digits 0 0 0, digits 0 1 0, digits 0 0 0, ?_⟩
    intro row col; cases row <;> cases col <;> apply Prod.ext <;>
      dsimp [Cycle.coefficient, balancedCycle, digits, axis, plus, times] <;> grind
  · have weight := weight_one (Scalar := Scalar) coordinates first second
    have pos := OrderedRing.mul_pos (scale_pos (Scalar := Scalar) coordinates)
      (show 0 < edgeWeight (Scalar := Scalar) coordinates first second by grind)
    unfold edgeEnergy cycleEdges balancedCycle normSq axis; grind
  · rw [cycle_expansion coordinates _ separated]
    unfold edgeEnergy centerForm balancedCycle normSq dot axis; grind

private def extremalCycle (ab ac p q r : Scalar) : Cycle Scalar :=
  ⟨axis 1,axis (-ab),axis (-ac),axis p,axis q,axis (-ab*ac*r)⟩

omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar] in
private theorem extremal_rank (ab ac p q r : Scalar) (product : p*q*r = 1)
    (hab : ab = 1 ∨ ab = -1) (unit : ac = 1 ∨ ac = -1) : (extremalCycle ab ac p q r).rankAtMostTwo := by
  refine ⟨digits 1 0 (-ab*ac*r), digits p (-ab) 0, digits 1 0 (ab*p*q), digits 0 1 (-ab*q), ?_⟩
  intro row col
  cases row <;> cases col <;> apply Prod.ext <;>
    dsimp [extremalCycle, Cycle.coefficient, digits, axis, plus, times] <;>
    rcases hab with rfl | rfl <;> rcases unit with rfl | rfl <;> grind

def weightedRoots (coordinates : List (Coordinate Label)) (ratio p q r : Scalar) : Prop :=
  p*q*r = 1 ∧ ratio*edgeWeight coordinates first second*p^2 = 1 ∧
  ratio*edgeWeight coordinates second third*q^2 = 1 ∧ ratio*edgeWeight coordinates third first*r^2 = 1

theorem frustrated_attainment (coordinates : List (Coordinate Label)) (separated : Cycle.separated coordinates)
    (frustrated : signProduct (Scalar := Scalar) coordinates = -1) (ratio p q r : Scalar)
    (root : inverseMean coordinates ratio) (roots : weightedRoots coordinates ratio p q r) :
    ∃ cycle : Cycle Scalar, cycle.rankAtMostTwo ∧ 0 < edgeEnergy coordinates cycle ∧
      quadratic coordinates cycle.support = (1-ratio)*edgeEnergy coordinates cycle := by
  let ab := centerSign (Scalar := Scalar) coordinates first second
  let ac := centerSign (Scalar := Scalar) coordinates first third
  let bc := centerSign (Scalar := Scalar) coordinates second third
  let cycle := extremalCycle ab ac p q r
  have hab := center_sign_unit (Scalar := Scalar) coordinates first second
  have hac := center_sign_unit (Scalar := Scalar) coordinates first third
  have hbc := center_sign_unit (Scalar := Scalar) coordinates second third
  have sign : ab*ac*bc = -1 := frustrated
  obtain ⟨prodpqr, h₁, h₂, h₃⟩ := roots
  have value : ratio * cycleEdges coordinates cycle = 3 := by
    change ab = 1 ∨ ab = -1 at hab
    change ac = 1 ∨ ac = -1 at hac
    dsimp [cycleEdges, cycle, extremalCycle, normSq, axis]
    rcases hab with hab | hab <;> rcases hac with hac | hac <;> rw [hab, hac] <;> grind
  have center : centerForm cycle.a cycle.b cycle.c ab ac bc = -3 := by
    change ab = 1 ∨ ab = -1 at hab
    change ac = 1 ∨ ac = -1 at hac
    change bc = 1 ∨ bc = -1 at hbc
    dsimp [centerForm, cycle, extremalCycle, axis, normSq, dot]
    rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc <;> grind
  have energyPos : 0 < cycleEdges coordinates cycle := by
    apply Classical.byContradiction
    intro opposite
    have bound := OrderedRing.mul_nonneg (show 0 ≤ ratio by have h := root.1; grind)
      (show 0 ≤ -cycleEdges coordinates cycle by grind)
    grind
  refine ⟨cycle, extremal_rank ab ac p q r prodpqr hab hac, OrderedRing.mul_pos (scale_pos coordinates) energyPos, ?_⟩
  rw [cycle_expansion coordinates cycle separated]
  change blockScale coordinates * (centerForm _ _ _ ab ac bc + cycleEdges coordinates cycle) = _
  rw [center]; unfold edgeEnergy
  have lifted := congrArg (blockScale (Scalar := Scalar) coordinates * ·) value
  grind

def perimeter (coordinates : List (Coordinate Label)) :=
  distance coordinates first second + distance coordinates second third + distance coordinates third first

section Parity
omit [LE Scalar] [LT Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar]

private theorem parity_power (count : Nat) : ((-1 : Scalar)^count) = if count % 2 = 0 then 1 else -1 := by
  induction count with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ count ih =>
    rw [Semiring.pow_succ, ih]
    by_cases even : count % 2 = 0
    · rw [if_pos even, if_neg (by omega)]; grind
    · rw [if_neg even, if_pos (by omega)]; grind

theorem sign_parity (coordinates : List (Coordinate Label)) :
    signProduct (Scalar := Scalar) coordinates = if perimeter coordinates % 2 = 0 then 1 else -1 := by
  rw [← parity_power, signProduct, perimeter, (entry_parameters coordinates first second).2,
      (entry_parameters coordinates first third).2, (entry_parameters coordinates second third).2,
      distance_symmetric coordinates first third, Semiring.pow_add, Semiring.pow_add]
  grind

end Parity

omit [LE Scalar] [LawfulOrderLT Scalar] [IsLinearOrder Scalar] [OrderedRing Scalar] in
theorem geometric_parameter (coordinates : List (Coordinate Label)) (ratio : Scalar) :
    inverseMean coordinates ratio ↔ 0 < ratio ∧ ratio^3 * 2^(perimeter coordinates) = 1 := by
  unfold inverseMean perimeter
  rw [(entry_parameters coordinates first second).1, (entry_parameters coordinates second third).1,
    (entry_parameters coordinates third first).1, Semiring.pow_add, Semiring.pow_add]
  grind

def OptimalRatio (coordinates : List (Coordinate Label)) (factor : Scalar) : Prop :=
  (∀ cycle : Cycle Scalar, cycle.rankAtMostTwo → factor*edgeEnergy coordinates cycle ≤ quadratic coordinates cycle.support) ∧
  ∃ cycle : Cycle Scalar, cycle.rankAtMostTwo ∧ 0 < edgeEnergy coordinates cycle ∧
    quadratic coordinates cycle.support = factor*edgeEnergy coordinates cycle

theorem even_code_optimum (coordinates : List (Coordinate Label)) (separated : Cycle.separated coordinates)
    (even : perimeter coordinates % 2 = 0) : OptimalRatio coordinates (1 : Scalar) := by
  have parity := sign_parity (Scalar := Scalar) coordinates
  rw [if_pos even] at parity
  obtain ⟨witness, rank, energy, equality⟩ := balanced_attainment (Scalar := Scalar) coordinates separated
  refine ⟨fun cycle _ => ?_, ⟨witness, rank, energy, ?_⟩⟩
  · have bound := balanced_gap coordinates cycle separated parity; grind
  · grind

theorem odd_code_optimum (coordinates : List (Coordinate Label)) (separated : Cycle.separated coordinates)
    (odd : perimeter coordinates % 2 = 1) (ratio p q r : Scalar) (root : inverseMean coordinates ratio)
    (roots : weightedRoots coordinates ratio p q r) : OptimalRatio coordinates (1-ratio) := by
  have parity := sign_parity (Scalar := Scalar) coordinates
  rw [if_neg (by omega)] at parity
  exact ⟨fun cycle rank => geometric_gap coordinates cycle separated rank ratio root,
    frustrated_attainment coordinates separated parity ratio p q r root roots⟩

end Frontiers.Quantum

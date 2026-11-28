import Std

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Frontiers.StatMech

structure Grid where
  width : Nat
  height : Nat
  deriving DecidableEq, Repr

def faceMasks (grid : Grid) : List Nat := List.range (2 ^ (grid.width * grid.height))

def horizontalEdges (grid : Grid) := grid.width * (grid.height + 1)

def verticalEdges (grid : Grid) := (grid.width + 1) * grid.height

def allSubsets (grid : Grid) : Nat := (1 <<< (2 ^ (grid.width * grid.height))) - 1

def blockSize (face : Nat) : Nat := 2 ^ face

def lowerBlocks (grid : Grid) (face : Nat) : Nat :=
  allSubsets grid / ((1 <<< blockSize face) + 1)

def faceColumn (grid : Grid) (face : Nat) : Nat := lowerBlocks grid face <<< blockSize face

def horizontalColumns (grid : Grid) : List Nat :=
  (List.range (horizontalEdges grid)).map fun index =>
    let above := if index < grid.width then 0 else faceColumn grid (index - grid.width)
    let below := if index < grid.width * grid.height then faceColumn grid index else 0
    above ^^^ below

def verticalColumns (grid : Grid) : List Nat :=
  (List.range (verticalEdges grid)).map fun index =>
    let column := index % (grid.width + 1)
    let face := index / (grid.width + 1) * grid.width + column
    let left := if column = 0 then 0 else faceColumn grid (face - 1)
    let right := if column = grid.width then 0 else faceColumn grid face
    left ^^^ right

def byDegree (grid : Grid) (edgeColumns : List Nat) : List Nat :=
  edgeColumns.foldl (fun groups edge =>
    let absent := allSubsets grid ^^^ edge
    (groups ++ [0]).zipWith (fun same previous => (same &&& absent) ||| (previous &&& edge))
      (0 :: groups)) [allSubsets grid]

def subsetCount (grid : Grid) (subsets : Nat) : Nat :=
  if subsets = 0 then 0 else
    (List.range (grid.width * grid.height)).foldl (fun packed face =>
      let lower := lowerBlocks grid face
      (packed &&& lower) + ((packed >>> blockSize face) &&& lower)) subsets

def negativeSubsets (grid : Grid) (frustration : Nat) : Nat :=
  (List.range (grid.width * grid.height)).foldl (fun negative face =>
    if frustration.testBit face then negative ^^^ faceColumn grid face else negative) 0

def signedCount (grid : Grid) (negative subsets : Nat) : Int :=
  (subsetCount grid subsets : Int) - 2 * (subsetCount grid (subsets &&& negative) : Int)

def coefficient (grid : Grid) (frustration horizontal vertical : Nat) : Int :=
  if horizontal ≤ horizontalEdges grid ∧ vertical ≤ verticalEdges grid then
    let row := ((byDegree grid (horizontalColumns grid))[horizontal]?).getD 0
    let column := ((byDegree grid (verticalColumns grid))[vertical]?).getD 0
    signedCount grid (negativeSubsets grid frustration) (row &&& column)
  else 0

def coefficients (grid : Grid) (frustration : Nat) : List Int :=
  (List.range (horizontalEdges grid + 1)).flatMap fun horizontal =>
    (List.range (verticalEdges grid + 1)).map (coefficient grid frustration horizontal)

def relabel (grid : Grid) (transpose mirrorX mirrorY : Bool) (mask : Nat) : Nat :=
  (List.range (grid.width * grid.height)).foldl (fun out loc =>
    let x := if transpose then loc / grid.width else loc % grid.width
    let y := if transpose then loc % grid.width else loc / grid.width
    let destX := if mirrorX then grid.width - 1 - x else x
    let destY := if mirrorY then grid.height - 1 - y else y
    if mask.testBit loc then out ||| (1 <<< (destX + grid.width * destY)) else out) 0

def orbit (grid : Grid) (mask : Nat) : List Nat :=
  (if grid.width = grid.height then [false, true] else [false]).flatMap fun transpose =>
    [false, true].flatMap fun mirrorX =>
      [false, true].map fun mirrorY => relabel grid transpose mirrorX mirrorY mask

def canonical (grid : Grid) (mask : Nat) : Nat := (orbit grid mask).foldl min mask

def representatives (grid : Grid) : List Nat :=
  (faceMasks grid).filter fun mask => canonical grid mask == mask

def SamePolynomial (grid : Grid) (left right : Nat) : Prop :=
  (∀ horizontal vertical, coefficient grid left horizontal vertical =
    coefficient grid right horizontal vertical) ∨
  (grid.width = grid.height ∧ ∀ horizontal vertical, coefficient grid left horizontal vertical =
    coefficient grid right vertical horizontal)

def coordinates (grid : Grid) : List (Nat × Nat) :=
  match grid.width, grid.height with
  | 2, 2 => [(2, 2), (2, 4)]
  | 3, 2 => [(2, 2), (4, 2), (6, 4)]
  | 4, 2 => [(4, 2), (4, 4), (6, 4), (8, 4)]
  | _, _ => [(2, 2), (2, 4), (4, 6)]

def probe (grid : Grid) (frustration : Nat) (degree : Nat × Nat) : Int × Int :=
  let direct := coefficient grid frustration degree.1 degree.2
  let swapped := if grid.width = grid.height then coefficient grid frustration degree.2 degree.1
    else direct
  (min direct swapped, max direct swapped)

def probeSignature (grid : Grid) (frustration : Nat) : List (Int × Int) :=
  (coordinates grid).map (probe grid frustration)

theorem probes_agree_of_same_polynomial (grid : Grid) {left right : Nat}
    (matchData : SamePolynomial grid left right) :
    probeSignature grid left = probeSignature grid right := by
  apply List.map_congr_left
  intro degree _
  rcases matchData with direct | ⟨square, transpose⟩
  · simp only [probe, direct]
  · simp only [probe, square, if_true, transpose]
    exact Prod.ext (Int.min_comm ..) (Int.max_comm ..)

def isotropicSignature (grid : Grid) (frustration : Nat) : List Int :=
  let stride := verticalEdges grid + 1
  let flattened := (coefficients grid frustration).zipIdx
  let grouped := flattened.foldl (fun (result : Array Int) item =>
    result.modify (item.2 / stride + item.2 % stride) (· + item.1))
    (Array.replicate (horizontalEdges grid + verticalEdges grid + 1) 0)
  grouped.toList

def ambiguous {α : Type} [DecidableEq α] (grid : Grid) (signature : Grid → Nat → α) : List (Nat × Nat) :=
  let entries := (representatives grid).map fun mask => (mask, signature grid mask)
  entries.flatMap fun first => entries.filterMap fun second =>
    if first.1 < second.1 ∧ first.2 = second.2 then some (first.1, second.1) else none

theorem listed_of_agreement {α : Type} [DecidableEq α] (grid : Grid) (signature : Grid → Nat → α)
    {left right : Nat} (leftRep : left ∈ representatives grid) (rightRep : right ∈ representatives grid)
    (order : left < right) (agreement : signature grid left = signature grid right) :
    (left, right) ∈ ambiguous grid signature := by
  apply List.mem_flatMap.mpr
  refine ⟨(left, signature grid left), List.mem_map.mpr ⟨left, leftRep, rfl⟩, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(right, signature grid right), List.mem_map.mpr ⟨right, rightRep, rfl⟩,
    by simp [order, agreement]⟩

def localResponsePower (grid : Grid) (degree frustration : Nat) : Int :=
  let edges := horizontalColumns grid ++ verticalColumns grid
  let cycles := ((byDegree grid edges)[degree]?).getD 0
  let negative := negativeSubsets grid frustration
  (edges.map fun edge => (signedCount grid negative (edge &&& cycles)) ^ 2).sum

theorem square_witness_patterns :
    canonical ⟨3, 3⟩ 94 = 94 ∧ canonical ⟨3, 3⟩ 118 = 118 := by decide +kernel

theorem square_witness_full_polynomial :
    coefficients ⟨3, 3⟩ 94 = coefficients ⟨3, 3⟩ 118 := by decide +kernel

theorem square_witness_local_response :
    localResponsePower ⟨3, 3⟩ 6 94 = 32 ∧
    localResponsePower ⟨3, 3⟩ 6 118 = 64 := by decide +kernel

theorem two_by_two_isotropic : ambiguous ⟨2, 2⟩ isotropicSignature = [] := by decide +kernel

theorem three_by_two_isotropic :
    ambiguous ⟨3, 2⟩ isotropicSignature = [(30, 45)] := by decide +kernel

theorem two_by_two_anisotropic : ambiguous ⟨2, 2⟩ probeSignature = [] := by decide +kernel

theorem three_by_two_anisotropic : ambiguous ⟨3, 2⟩ probeSignature = [] := by decide +kernel

theorem four_by_two_anisotropic : ambiguous ⟨4, 2⟩ probeSignature = [] := by decide +kernel

private def squareReps : List Nat := [
  0, 1, 2, 3, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 27, 28, 29, 30, 31,
  40, 41, 42, 43, 45, 47, 56, 57, 58, 59, 61, 63, 68, 69, 70, 71, 78, 79, 84, 85, 86, 87,
  94, 95, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 117,
  118, 119, 121, 122, 123, 124, 125, 126, 127, 170, 171, 173, 175, 186, 187, 189, 191, 229,
  231, 238, 239, 245, 247, 254, 255, 325, 327, 335, 341, 343, 351, 365, 367, 381, 383, 495, 511]

private theorem square_reps_checked : representatives ⟨3, 3⟩ = squareReps := by decide +kernel

theorem orbit_counts : (representatives ⟨2, 2⟩).length = 6 ∧
    (representatives ⟨3, 2⟩).length = 24 ∧ (representatives ⟨4, 2⟩).length = 76 ∧
    (representatives ⟨3, 3⟩).length = 102 := by
  rw [square_reps_checked]
  decide +kernel

theorem square_three_probes :
    ambiguous ⟨3, 3⟩ probeSignature = [(94, 118)] := by
  unfold ambiguous
  rw [square_reps_checked]
  decide +kernel

private theorem square_finite_match : ∀ horizontal vertical : Fin 13,
    coefficient ⟨3, 3⟩ 94 horizontal vertical = coefficient ⟨3, 3⟩ 118 horizontal vertical := by
  decide +kernel

theorem square_witness_same_polynomial : SamePolynomial ⟨3, 3⟩ 94 118 := by
  left
  intro horizontal vertical
  by_cases valid : horizontal ≤ 12 ∧ vertical ≤ 12
  · exact square_finite_match ⟨horizontal, by omega⟩ ⟨vertical, by omega⟩
  · simp [coefficient, horizontalEdges, verticalEdges, valid]

theorem square_anisotropic_classification {left right : Nat}
    (leftRep : left ∈ representatives ⟨3, 3⟩) (rightRep : right ∈ representatives ⟨3, 3⟩)
    (order : left < right) : SamePolynomial ⟨3, 3⟩ left right ↔ left = 94 ∧ right = 118 := by
  constructor
  · intro sameData
    have listed := listed_of_agreement _ _ leftRep rightRep order (probes_agree_of_same_polynomial _ sameData)
    simpa [square_three_probes] using listed
  · rintro ⟨rfl, rfl⟩
    exact square_witness_same_polynomial

theorem rectangle_reconstruction (grid : Grid)
    (shape : grid = ⟨2, 2⟩ ∨ grid = ⟨3, 2⟩ ∨ grid = ⟨4, 2⟩) {left right : Nat}
    (leftRep : left ∈ representatives grid) (rightRep : right ∈ representatives grid)
    (order : left < right) : ¬ SamePolynomial grid left right := by
  intro matchData
  have listed := listed_of_agreement grid _ leftRep rightRep order (probes_agree_of_same_polynomial _ matchData)
  rcases shape with rfl | rfl | rfl <;>
    simp [two_by_two_anisotropic, three_by_two_anisotropic, four_by_two_anisotropic] at listed

theorem SamePolynomial.symm {grid : Grid} {left right : Nat} (matchData : SamePolynomial grid left right) :
    SamePolynomial grid right left := by
  rcases matchData with direct | ⟨square, transpose⟩
  · exact Or.inl fun horizontal vertical => (direct horizontal vertical).symm
  · exact Or.inr ⟨square, fun horizontal vertical => (transpose vertical horizontal).symm⟩

theorem square_response_reconstruction {left right : Nat} (leftRep : left ∈ representatives ⟨3, 3⟩)
    (rightRep : right ∈ representatives ⟨3, 3⟩) (sameData : SamePolynomial ⟨3, 3⟩ left right)
    (samePower : localResponsePower ⟨3, 3⟩ 6 left = localResponsePower ⟨3, 3⟩ 6 right) : left = right := by
  obtain ⟨low, high⟩ := square_witness_local_response
  rcases Nat.lt_trichotomy left right with less | equal | greater
  · obtain ⟨rfl, rfl⟩ := (square_anisotropic_classification leftRep rightRep less).mp sameData
    omega
  · exact equal
  · obtain ⟨rfl, rfl⟩ := (square_anisotropic_classification rightRep leftRep greater).mp sameData.symm
    omega

end Frontiers.StatMech

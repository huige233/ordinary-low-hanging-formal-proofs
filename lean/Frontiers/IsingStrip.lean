import Std

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Frontiers.IsingStrip

open Lean.Grind

inductive Column | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 deriving DecidableEq, Repr

abbrev Strip := List Column
abbrev Boundary (Scalar : Type) := Column → Scalar

def Column.mask : Column → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3
  | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7

def reflect : Column → Column
  | .c1 => .c4 | .c4 => .c1 | .c3 => .c6 | .c6 => .c3 | other => other

def bits : Column → Bool × Bool × Bool
  | .c0 => (false, false, false) | .c1 => (true, false, false)
  | .c2 => (false, true, false) | .c3 => (true, true, false)
  | .c4 => (false, false, true) | .c5 => (true, false, true)
  | .c6 => (false, true, true) | .c7 => (true, true, true)

def distance (left right : Column) : Nat :=
  ((bits left).1 ^^ (bits right).1).toNat + ((bits left).2.1 ^^ (bits right).2.1).toNat +
    ((bits left).2.2 ^^ (bits right).2.2).toNat

def horizontalDegree : Column → Nat
  | .c0 => 0 | .c5 => 4 | _ => 2

def negative (frustration selection : Column) : Bool :=
  ((bits frustration).1 && (bits selection).1) ^^ ((bits frustration).2.1 && (bits selection).2.1) ^^
    ((bits frustration).2.2 && (bits selection).2.2)

def mirrorWord (word : Strip) : Strip := (word.map reflect).reverse

variable {Scalar : Type} [CommRing Scalar]

def sum8 (values : Boundary Scalar) : Scalar :=
  values .c0 + values .c1 + values .c2 + values .c3 +
    values .c4 + values .c5 + values .c6 + values .c7

def seam (vertical : Scalar) (left right : Column) : Scalar := vertical ^ distance left right

def mark (horizontal : Scalar) (frustration selection : Column) : Scalar :=
  if negative frustration selection then -(horizontal ^ horizontalDegree selection)
  else horizontal ^ horizontalDegree selection

def applyMark (horizontal : Scalar) (frustration : Column) (field : Boundary Scalar) : Boundary Scalar :=
  fun selection => mark horizontal frustration selection * field selection

def connect (vertical : Scalar) (field : Boundary Scalar) : Boundary Scalar :=
  fun current => sum8 fun previous => field previous * seam vertical previous current

def next (horizontal vertical : Scalar) (frustration : Column) (field : Boundary Scalar) :=
  connect vertical (applyMark horizontal frustration field)

def advance (horizontal vertical : Scalar) (word : Strip) (field : Boundary Scalar) : Boundary Scalar :=
  word.foldl (fun previous frustration => next horizontal vertical frustration previous) field

def outside (vertical : Scalar) : Boundary Scalar := seam vertical .c0

def partition (horizontal vertical : Scalar) (word : Strip) : Scalar :=
  advance horizontal vertical word (outside vertical) .c0

def dot (first second : Boundary Scalar) : Scalar := sum8 fun position => first position * second position

private theorem reflect_involution (column : Column) : reflect (reflect column) = column := by
  cases column <;> rfl

private theorem reflected_distance (left right : Column) : distance (reflect left) (reflect right) = distance left right := by
  cases left <;> cases right <;> decide

private theorem distance_symm (left right : Column) : distance left right = distance right left := by
  cases left <;> cases right <;> decide

private theorem reflected_mark (horizontal : Scalar) (frustration selection : Column) :
    mark horizontal (reflect frustration) (reflect selection) = mark horizontal frustration selection := by
  cases frustration <;> cases selection <;> rfl

private theorem sum_reflect (field : Boundary Scalar) : sum8 (fun position => field (reflect position)) = sum8 field := by
  dsimp [sum8, reflect]
  grind

private theorem sum_swap (field : Column → Column → Scalar) :
    (sum8 fun first => sum8 fun second => field first second) =
    (sum8 fun second => sum8 fun first => field first second) := by
  dsimp [sum8]
  grind

private theorem scale_sum (scale : Scalar) (field : Boundary Scalar) :
    scale * sum8 field = sum8 (fun position => scale * field position) := by
  dsimp [sum8]
  grind

private theorem transpose_connection (vertical : Scalar) (first second : Boundary Scalar) :
    dot (connect vertical first) second = dot first (connect vertical second) := by
  unfold dot connect
  calc
    _ = sum8 (fun dest => sum8 fun src => first src * (second dest * seam vertical dest src)) := by
      congr 1; funext dest
      rw [CommRing.mul_comm, scale_sum]
      congr 1; funext src
      unfold seam
      rw [distance_symm src dest]
      grind
    _ = _ := by
      rw [sum_swap]
      congr 1; funext src
      exact (scale_sum _ _).symm

private theorem transpose_mark (horizontal : Scalar) (frustration : Column) (first second : Boundary Scalar) :
    dot (applyMark horizontal frustration first) second = dot first (applyMark horizontal frustration second) := by
  unfold dot
  congr 1; funext pos
  dsimp [applyMark]
  grind

private theorem reverse_tail (horizontal vertical : Scalar) (word : Strip) (field : Boundary Scalar) :
    advance horizontal vertical word (connect vertical field) .c0 =
      dot field (advance horizontal vertical word.reverse (outside vertical)) := by
  induction word generalizing field with
  | nil =>
    change (sum8 fun previous => field previous * seam vertical previous .c0) =
      sum8 fun previous => field previous * seam vertical .c0 previous
    congr 1; funext pos
    simp only [seam, distance_symm pos .c0]
  | cons first rest ih =>
    rw [List.reverse_cons]
    change advance horizontal vertical rest (connect vertical (applyMark horizontal first (connect vertical field))) .c0 = _
    rw [ih, transpose_mark, transpose_connection]
    simp [advance, List.foldl_append, next]

theorem partition_cut (horizontal vertical : Scalar) (left right : Strip) (center : Column) :
    partition horizontal vertical (left ++ center :: right) =
      dot (applyMark horizontal center (advance horizontal vertical left (outside vertical)))
        (advance horizontal vertical right.reverse (outside vertical)) := by
  unfold partition advance
  rw [List.foldl_append]
  exact reverse_tail horizontal vertical right _

private theorem next_reflect (horizontal vertical : Scalar) (frustration : Column) (field : Boundary Scalar)
    (position : Column) :
    next horizontal vertical (reflect frustration) (fun index => field (reflect index)) position =
      next horizontal vertical frustration field (reflect position) := by
  unfold next connect
  rw [← sum_reflect]
  congr 1; funext src
  simp only [applyMark, reflect_involution, reflected_mark, seam]
  rw [← reflected_distance src (reflect position), reflect_involution]

private theorem advance_reflect (horizontal vertical : Scalar) (word : Strip) (field : Boundary Scalar) :
    advance horizontal vertical (word.map reflect) (fun index => field (reflect index)) =
      fun position => advance horizontal vertical word field (reflect position) := by
  induction word generalizing field with
  | nil => rfl
  | cons first rest ih =>
    change advance horizontal vertical (rest.map reflect) (next horizontal vertical (reflect first)
      (fun index => field (reflect index))) = _
    rw [show next horizontal vertical (reflect first) (fun index => field (reflect index)) =
      (fun index => next horizontal vertical first field (reflect index)) from
        funext (fun pos => next_reflect horizontal vertical first field pos)]
    exact ih _

private theorem mirror_outside (vertical : Scalar) : (fun pos => outside vertical (reflect pos)) = outside vertical := by
  funext pos
  change vertical ^ distance (reflect .c0) (reflect pos) = vertical ^ distance .c0 pos
  rw [reflected_distance]

def coreLeft : Strip := [.c6, .c3, .c1]
def coreRight : Strip := [.c6, .c6, .c1]

private theorem core_interference (horizontal vertical : Scalar) (field : Boundary Scalar) :
    dot (applyMark horizontal .c3 (next horizontal vertical .c6 field))
        (next horizontal vertical .c1 (fun pos => field (reflect pos))) =
      dot (applyMark horizontal .c6 (next horizontal vertical .c6 field))
        (next horizontal vertical .c1 (fun pos => field (reflect pos))) := by
  dsimp [dot, next, connect, applyMark, mark, seam, sum8, bits, negative, distance, Bool.xor,
    Bool.toNat, horizontalDegree, reflect]
  grind

theorem mirror_padding_collision (horizontal vertical : Scalar) (padding : Strip) :
    partition horizontal vertical (padding ++ coreLeft ++ mirrorWord padding) =
      partition horizontal vertical (padding ++ coreRight ++ mirrorWord padding) := by
  have mirrored := advance_reflect horizontal vertical padding (outside vertical)
  rw [mirror_outside] at mirrored
  change partition horizontal vertical (padding ++ [.c6, .c3, .c1] ++ mirrorWord padding) =
    partition horizontal vertical (padding ++ [.c6, .c6, .c1] ++ mirrorWord padding)
  have regroup (middle : Column) : padding ++ [.c6, middle, .c1] ++ mirrorWord padding =
    (padding ++ [.c6]) ++ middle :: .c1 :: mirrorWord padding := by simp
  rw [regroup, regroup, partition_cut, partition_cut, List.reverse_cons]
  simp only [mirrorWord, List.reverse_reverse]
  simp only [advance, List.foldl_append, List.foldl_cons, List.foldl_nil] at mirrored ⊢
  rw [mirrored]
  exact core_interference ..

def imbalance (word : Strip) : Int :=
  ((word.count .c3 : Nat) : Int) - ((word.count .c6 : Nat) : Int)

def RectEquivalent (left right : Strip) : Prop :=
  right = left ∨ right = left.reverse ∨ right = left.map reflect ∨ right = mirrorWord left

private theorem imbalance_append (left right : Strip) : imbalance (left ++ right) = imbalance left + imbalance right := by
  simp [imbalance]
  omega

private theorem imbalance_reverse (word : Strip) : imbalance word.reverse = imbalance word := by simp [imbalance]

private theorem imbalance_reflect (word : Strip) : imbalance (word.map reflect) = -imbalance word := by
  induction word with
  | nil => simp [imbalance]
  | cons first rest ih =>
    change imbalance ([reflect first] ++ rest.map reflect) = -imbalance ([first] ++ rest)
    rw [imbalance_append, imbalance_append, ih]
    have singleton : imbalance [reflect first] = -imbalance [first] := by cases first <;> decide
    omega

theorem mirror_padding_inequivalent (padding : Strip) :
    ¬ RectEquivalent (padding ++ coreLeft ++ mirrorWord padding) (padding ++ coreRight ++ mirrorWord padding) := by
  have left : imbalance coreLeft = 0 := by decide
  have right : imbalance coreRight = -2 := by decide
  have reflected := imbalance_reflect padding
  have invariant {first second : Strip} (same : RectEquivalent first second) :
      imbalance second = imbalance first ∨ imbalance second = -imbalance first := by
    rcases same with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (imbalance_reverse _)
    · exact Or.inr (imbalance_reflect _)
    · exact Or.inr ((imbalance_reverse _).trans (imbalance_reflect _))
  intro same
  have either := invariant same
  simp only [imbalance_append, mirrorWord, imbalance_reverse, reflected, left, right] at either
  omega

def fromBits : Bool → Bool → Bool → Column
  | false, false, false => .c0 | true, false, false => .c1
  | false, true, false => .c2 | true, true, false => .c3
  | false, false, true => .c4 | true, false, true => .c5
  | false, true, true => .c6 | true, true, true => .c7

def transposeThree (first middle last : Column) : Strip :=
  [fromBits (bits first).1 (bits middle).1 (bits last).1,
   fromBits (bits first).2.1 (bits middle).2.1 (bits last).2.1,
   fromBits (bits first).2.2 (bits middle).2.2 (bits last).2.2]

theorem square_dihedral_inequivalent : ¬ RectEquivalent coreLeft coreRight ∧
    ¬ RectEquivalent (transposeThree .c6 .c3 .c1) coreRight := by
  unfold RectEquivalent
  decide

def centered (padding : Strip) (middle : Column) : Strip := padding ++ [.c6, middle, .c1] ++ mirrorWord padding

private theorem extract_three (count : Nat) (before after : Strip) (first middle last : Column) (size : before.length = count) :
    ((before ++ [first, middle, last] ++ after).drop count).take 3 = [first, middle, last] := by
  rw [← size, List.append_assoc, List.drop_left]
  rfl

theorem padded_orbits_injective {left right : Strip} {first second : Column} (width : left.length = right.length)
    (same : RectEquivalent (centered left first) (centered right second)) : left = right ∧ first = second := by
  let cut (word : Strip) := (word.drop left.length).take 3
  have rightCore : cut (centered right second) = [.c6, second, .c1] := extract_three _ _ _ _ _ _ width.symm
  have direct : cut (centered left first) = [.c6, first, .c1] := extract_three _ _ _ _ _ _ rfl
  have reversed : cut (centered left first).reverse = [.c1, first, .c6] := by
    simp only [cut, centered, List.reverse_append, ← List.append_assoc]
    apply extract_three
    simp [mirrorWord]
  have reflected : cut ((centered left first).map reflect) = [.c3, reflect first, .c4] := by
    simp only [cut, centered, List.map_append]
    apply extract_three
    exact List.length_map _
  have rotated : cut (mirrorWord (centered left first)) = [.c4, reflect first, .c3] := by
    change cut ((centered left first).map reflect).reverse = _
    simp only [cut, centered, List.map_append, List.reverse_append, ← List.append_assoc]
    apply extract_three
    simp [mirrorWord]
  rcases same with equal | equal | equal | equal
  · have block := congrArg cut equal
    rw [rightCore, direct] at block
    have beginnings := congrArg (fun word : Strip => word.take left.length) equal
    have leftPrefix : (centered left first).take left.length = left := by
      simp only [centered, List.append_assoc, List.take_left]
    have rightPrefix : (centered right second).take left.length = right := by
      rw [width]; simp only [centered, List.append_assoc, List.take_left]
    change (centered right second).take left.length = (centered left first).take left.length at beginnings
    rw [rightPrefix, leftPrefix] at beginnings
    exact ⟨beginnings.symm, ((List.cons.inj (List.cons.inj block).2).1).symm⟩
  · have block := congrArg cut equal
    rw [rightCore, reversed] at block
    cases block
  · have block := congrArg cut equal
    rw [rightCore, reflected] at block
    cases block
  · have block := congrArg cut equal
    rw [rightCore, rotated] at block
    cases block

def character (frustration selection : Column) : Int := if negative frustration selection then -1 else 1

def scaledHorizontal (selection : Column) : Int :=
  3 ^ horizontalDegree selection * 4 ^ (4 - horizontalDegree selection)

def scaledSeam (left right : Column) : Int := 4 ^ (3 - distance left right)

def scaledConnect (field : Boundary Int) : Boundary Int :=
  fun selection => sum8 fun source => scaledSeam source selection * field source

def scaledNext (frustration : Column) (field : Boundary Int) : Boundary Int :=
  scaledConnect fun selection => scaledHorizontal selection * (character frustration selection * field selection)

def scanReversed : Strip → Boundary Int
  | [] => scaledSeam .c0
  | added :: previous => scaledNext added (scanReversed previous)

def scaledPartition (word : Strip) : Int := scanReversed word.reverse .c0

def rightProbe (word : Strip) (added : Column) : Int := scaledPartition (word ++ [added])

private theorem cast_sum8 (values : Boundary Int) : ((sum8 (Scalar := Int) values : Int) : Rat) = sum8 (fun pos => (values pos : Rat)) := by
  simp only [sum8, Rat.intCast_add]

private theorem scaled_step_physical (frustration : Column) (field : Boundary Int) (unscaled : Boundary Rat)
    (factor : Rat) (matched : ∀ pos, (field pos : Rat) = factor * unscaled pos) (pos : Column) :
    (scaledNext frustration field pos : Rat) = (4 ^ 7 * factor) * next (3 / 4 : Rat) (1 / 4) frustration unscaled pos := by
  unfold scaledNext scaledConnect next connect
  rw [cast_sum8, scale_sum]
  congr 1; funext src
  simp only [Rat.intCast_mul, matched, applyMark]
  have seamValue : (scaledSeam src pos : Rat) = 4 ^ 3 * seam (1 / 4 : Rat) src pos := by
    cases src <;> cases pos <;> decide +kernel
  have markValue : (scaledHorizontal src : Rat) * (character frustration src : Rat) =
      4 ^ 4 * mark (3 / 4 : Rat) frustration src := by cases src <;> cases frustration <;> decide +kernel
  rw [seamValue]
  grind

private theorem scaled_boundary_physical (backward : Strip) (pos : Column) :
    (scanReversed backward pos : Rat) = 4 ^ (7 * backward.length + 3) *
      advance (3 / 4 : Rat) (1 / 4) backward.reverse (outside (1 / 4)) pos := by
  induction backward generalizing pos with
  | nil => cases pos <;> decide +kernel
  | cons first tail ih =>
    have exponent : 7 * (first :: tail).length + 3 = 7 + (7 * tail.length + 3) := by simp; omega
    rw [exponent, Semiring.pow_add]
    simp only [List.reverse_cons, advance, List.foldl_append, List.foldl_cons, List.foldl_nil, scanReversed]
    exact scaled_step_physical first _ _ _ ih pos

theorem scaled_partition_physical (word : Strip) :
    (scaledPartition word : Rat) = 4 ^ (7 * word.length + 3) * partition (3 / 4 : Rat) (1 / 4) word := by
  simpa only [scaledPartition, partition, List.length_reverse, List.reverse_reverse] using
    scaled_boundary_physical word.reverse .c0

private def undoConnect (field : Boundary Int) : Boundary Int :=
  fun selection => sum8 fun source => (-1) ^ distance source selection * scaledSeam source selection * field source

private theorem undo_connect_identity (field : Boundary Int) (position : Column) :
    undoConnect (scaledConnect field) position = 3375 * field position := by
  cases position <;> dsimp [undoConnect, scaledConnect, scaledSeam, sum8, distance, bits, Bool.xor,
    Bool.toNat] <;> grind

private theorem scaled_connect_injective {first second : Boundary Int} (same : scaledConnect first = scaledConnect second) :
    first = second := by
  funext pos
  have both := congrArg (fun readings => undoConnect readings pos) same
  change undoConnect (scaledConnect first) pos = undoConnect (scaledConnect second) pos at both
  rw [undo_connect_identity, undo_connect_identity] at both
  omega

private theorem next_residue (frustration position : Column) (field : Boundary Int) (unit : field .c0 % 3 = 1) :
    scaledNext frustration field position % 3 = 1 := by
  cases frustration <;> cases position <;>
    dsimp [scaledNext, scaledConnect, scaledHorizontal, scaledSeam, character, horizontalDegree, sum8,
      distance, negative, bits, Bool.xor, Bool.toNat] <;> simp (config := { ground := true }) <;> omega

theorem boundary_residue (reverseWord : Strip) (position : Column) : scanReversed reverseWord position % 3 = 1 := by
  induction reverseWord generalizing position with
  | nil => cases position <;> decide
  | cons added previous ih => exact next_residue added position _ (ih .c0)

private theorem peel_fields {first second : Column} {left right : Boundary Int}
    (leftUnit : ∀ pos, left pos % 3 = 1) (rightUnit : ∀ pos, right pos % 3 = 1)
    (equal : scaledNext first left = scaledNext second right) : first = second ∧ left = right := by
  have raw := scaled_connect_injective equal
  have signed (pos : Column) : character first pos * left pos = character second pos * right pos := by
    have item := congrFun raw pos
    change scaledHorizontal pos * (character first pos * left pos) = scaledHorizontal pos * (character second pos * right pos) at item
    cases pos <;> dsimp [scaledHorizontal, horizontalDegree] at item <;> omega
  have agree (pos : Column) : negative first pos = negative second pos := by
    have item := signed pos
    have unitLeft := leftUnit pos
    have unitRight := rightUnit pos
    cases one : negative first pos <;> cases two : negative second pos <;>
      simp [character, one, two] at item ⊢ <;> omega
  have top := agree .c1
  have middle := agree .c2
  have bottom := agree .c4
  have matchColumn : first = second := by
    cases first <;> cases second <;> simp [negative, bits, Bool.xor] at top middle bottom ⊢
  subst second
  refine ⟨rfl, ?_⟩
  funext pos
  have item := signed pos
  cases sign : negative first pos <;> simpa [character, sign] using item

theorem rooted_reconstruction {left right : Strip} (width : left.length = right.length)
    (equal : scanReversed left = scanReversed right) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons first tail ih =>
    cases right with
    | nil => simp at width
    | cons second other =>
      obtain ⟨rfl, peeled⟩ := peel_fields (boundary_residue tail) (boundary_residue other) equal
      exact congrArg (List.cons first) (ih (by simpa using width) peeled)

private def walsh (field : Boundary Int) : Boundary Int :=
  fun frustration => sum8 fun selection => character frustration selection * field selection

private theorem walsh_twice (field : Boundary Int) (pos : Column) : walsh (walsh field) pos = 8 * field pos := by
  cases pos <;> dsimp [walsh, sum8, character, negative, bits, Bool.xor] <;> grind

private theorem probe_transform (word : Strip) (added : Column) :
    rightProbe word added = walsh (fun selection => scaledSeam selection .c0 * scaledHorizontal selection *
      scanReversed word.reverse selection) added := by
  simp only [rightProbe, scaledPartition, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, scanReversed, scaledNext, scaledConnect, walsh]
  congr 1; funext pos
  grind

theorem eight_probes_reconstruct {left right : Strip} (width : left.length = right.length)
    (observed : ∀ added, rightProbe left added = rightProbe right added) : left = right := by
  have profiles := funext observed
  simp only [funext (probe_transform left), funext (probe_transform right)] at profiles
  have recovered (pos : Column) : scanReversed left.reverse pos = scanReversed right.reverse pos := by
    have raw := congrArg (fun readings => walsh readings pos) profiles
    dsimp only at raw
    rw [walsh_twice, walsh_twice] at raw
    cases pos <;> dsimp [scaledSeam, scaledHorizontal, horizontalDegree, distance, bits, Bool.xor, Bool.toNat] at raw <;>
      simp (config := { ground := true }) at raw <;> omega
  have reversed := rooted_reconstruction (left := left.reverse) (right := right.reverse)
    (by simpa using width) (funext recovered)
  simpa using congrArg List.reverse reversed

theorem physical_eight_probes_reconstruct {left right : Strip} (width : left.length = right.length)
    (observed : ∀ added, partition (3 / 4 : Rat) (1 / 4) (left ++ [added]) =
      partition (3 / 4 : Rat) (1 / 4) (right ++ [added])) : left = right := by
  apply eight_probes_reconstruct width
  intro added
  apply Rat.intCast_inj.mp
  simp only [rightProbe, scaled_partition_physical, List.length_append, width, observed]

theorem no_context_free_replacement {left right : Strip} (width : left.length = right.length) (different : left ≠ right) :
    ∃ added, rightProbe left added ≠ rightProbe right added := by
  apply Classical.byContradiction
  intro none
  exact different (eight_probes_reconstruct width fun added => Classical.byContradiction fun distinct => none ⟨added, distinct⟩)

theorem some_right_probe_separates (padding : Strip) :
    ∃ added, rightProbe (padding ++ coreLeft ++ mirrorWord padding) added ≠
      rightProbe (padding ++ coreRight ++ mirrorWord padding) added := by
  apply no_context_free_replacement (by simp [coreLeft, coreRight])
  exact fun equal => mirror_padding_inequivalent padding (Or.inl equal.symm)

private def scaleField (factor : Int) (field : Boundary Int) : Boundary Int := fun pos => factor * field pos

private theorem scale_next (factor : Int) (column : Column) (field : Boundary Int) :
    scaleField factor (scaledNext column field) = scaledNext column (scaleField factor field) := by
  funext pos
  dsimp [scaleField, scaledNext, scaledConnect, sum8]
  grind

private theorem scale_beginning (factor : Int) : scaleField factor (scanReversed []) =
    scaledConnect (fun pos => if pos = .c0 then factor else 0) := by
  funext pos
  simp [scaleField, scanReversed, scaledConnect, sum8]
  grind

private theorem scaled_unit {factor : Int} (unit : factor % 3 = 1) (word : Strip) (pos : Column) :
    scaleField factor (scanReversed word) pos % 3 = 1 := by
  unfold scaleField
  rw [Int.mul_emod, unit, boundary_residue]
  decide

private theorem distinguish_beginning {factor other : Int} (unit : other % 3 = 1) (col : Column) (word : Strip) :
    scaleField factor (scanReversed []) ≠ scaleField other (scanReversed (col :: word)) := by
  intro same
  change scaleField factor (scanReversed []) = scaleField other (scaledNext col (scanReversed word)) at same
  rw [scale_beginning, scale_next] at same
  have separated := congrFun (scaled_connect_injective same) .c1
  change 0 = scaledHorizontal .c1 * (character col .c1 * scaleField other (scanReversed word) .c1) at separated
  have nonzero := scaled_unit unit word .c1
  cases sign : negative col .c1 <;> simp [scaledHorizontal, horizontalDegree, character, sign] at separated <;> omega

private theorem proportional_rooted_reconstruction {left right : Strip} {factor other : Int}
    (one : factor % 3 = 1) (two : other % 3 = 1)
    (same : scaleField factor (scanReversed left) = scaleField other (scanReversed right)) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons col word => exact False.elim (distinguish_beginning two col word same)
  | cons first tail ih =>
    cases right with
    | nil => exact False.elim (distinguish_beginning one first tail same.symm)
    | cons second rest =>
      change scaleField factor (scaledNext first (scanReversed tail)) = scaleField other (scaledNext second (scanReversed rest)) at same
      rw [scale_next, scale_next] at same
      obtain ⟨rfl, peeled⟩ := peel_fields (scaled_unit one tail) (scaled_unit two rest) same
      exact congrArg (List.cons first) (ih peeled)

private theorem scaled_probe_transform (factor : Int) (word : Strip) (added : Column) :
    factor * rightProbe word added = walsh (fun pos => scaledSeam pos .c0 * scaledHorizontal pos *
      scaleField factor (scanReversed word.reverse) pos) added := by
  rw [probe_transform]
  dsimp [walsh, sum8, scaleField]
  grind

private theorem proportional_readings_reconstruct {left right : Strip} {factor other : Int}
    (one : factor % 3 = 1) (two : other % 3 = 1)
    (data : ∀ added, factor * rightProbe left added = other * rightProbe right added) : left = right := by
  have profiles := funext data
  simp only [funext (scaled_probe_transform factor left), funext (scaled_probe_transform other right)] at profiles
  have recover (pos : Column) : scaleField factor (scanReversed left.reverse) pos = scaleField other (scanReversed right.reverse) pos := by
    have raw := congrArg (fun values => walsh values pos) profiles
    dsimp only at raw
    rw [walsh_twice, walsh_twice] at raw
    cases pos <;> dsimp [scaledSeam, scaledHorizontal, horizontalDegree, distance, bits, Bool.xor, Bool.toNat] at raw <;>
      simp (config := { ground := true }) at raw <;> omega
  exact List.reverse_inj.mp (proportional_rooted_reconstruction one two (funext recover))

def physicalProbe (word : Strip) (added : Column) : Rat := partition (3 / 4 : Rat) (1 / 4) (word ++ [added])

theorem projective_physical_probes_reconstruct {left right : Strip}
    (observed : ∀ added, physicalProbe right .c0 * physicalProbe left added =
      physicalProbe left .c0 * physicalProbe right added) : left = right := by
  apply proportional_readings_reconstruct (factor := rightProbe right .c0) (other := rightProbe left .c0)
    (boundary_residue (right ++ [Column.c0]).reverse .c0) (boundary_residue (left ++ [Column.c0]).reverse .c0)
  intro added
  change rightProbe right .c0 * rightProbe left added = rightProbe left .c0 * rightProbe right added
  apply Rat.intCast_inj.mp
  simp only [rightProbe, Rat.intCast_mul, scaled_partition_physical, List.length_append, List.length_cons, List.length_nil]
  have matchReadings := observed added
  unfold physicalProbe at matchReadings
  grind

end Frontiers.IsingStrip

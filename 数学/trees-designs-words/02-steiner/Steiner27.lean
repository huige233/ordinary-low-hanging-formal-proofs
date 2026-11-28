import Lean
import SteinerData

namespace Steiner27

abbrev Point := Fin 27
abbrev Shape := Fin 5
abbrev Block := Shape × Point

def translate (offset point : Point) : Point := Fin.ofNat (point.val + offset.val)
def relative (origin point : Point) : Point := Fin.ofNat (point.val + (27 - origin.val))
def inverse (offset : Point) : Point := relative offset 0

@[simp] theorem relative_translate (offset point : Point) :
    relative offset (translate offset point) = point := by
  apply Fin.ext
  simp only [relative, translate, Fin.ofNat]
  omega

@[simp] theorem translate_relative (offset point : Point) :
    translate offset (relative offset point) = point := by
  apply Fin.ext
  simp only [relative, translate, Fin.ofNat]
  omega

@[simp] theorem relative_self (point : Point) : relative point point = 0 := by
  apply Fin.ext
  simp only [relative, Fin.ofNat]
  change (point.val + (27 - point.val)) % 27 = 0
  omega

@[simp] theorem translate_zero (offset : Point) : translate offset 0 = offset := by
  apply Fin.ext
  change (0 + offset.val) % 27 = offset.val
  omega

@[simp] theorem relative_equal (offset left right : Point) :
    relative offset left = relative offset right ↔ left = right := by
  constructor
  · intro h
    simpa using congrArg (translate offset) h
  · rintro rfl
    rfl

@[simp] theorem relative_eq_zero (offset point : Point) :
    relative offset point = 0 ↔ point = offset := by
  rw [← relative_self offset, relative_equal]

@[simp] theorem relative_inverse (offset point : Point) :
    relative (inverse offset) point = translate offset point := by
  apply Fin.ext
  change (point.val + (27 - (0 + (27 - offset.val)) % 27)) % 27 = (point.val + offset.val) % 27
  omega

def leftOffset (kind : Shape) : Point := Fin.ofNat (#[9, 1, 4, 5, 6] : Array Nat)[kind.val]!
def rightOffset (kind : Shape) : Point := Fin.ofNat (#[18, 3, 11, 15, 14] : Array Nat)[kind.val]!

def contains (block : Block) (point : Point) : Bool :=
  let pos := relative block.2 point
  pos == 0 || pos == leftOffset block.1 || pos == rightOffset block.1

def move (offset : Point) (block : Block) : Block := (block.1, translate offset block.2)

@[simp] theorem contains_move (offset : Point) (block : Block) (point : Point) :
    contains (move offset block) point = contains block (relative offset point) := by
  have h : relative (translate offset block.2) point = relative block.2 (relative offset point) := by
    apply Fin.ext
    simp only [relative, translate, Fin.ofNat]
    omega
  simp only [contains, move, h]

def IsSteinerTripleSystem : Prop :=
  (∀ block : Block, ∃ first second third : Point,
    first ≠ second ∧ first ≠ third ∧ second ≠ third ∧ ∀ point : Point,
    contains block point = true ↔ point = first ∨ point = second ∨ point = third) ∧
  (∀ first second : Point, first ≠ second → ∃ block : Block,
    contains block first = true ∧ contains block second = true ∧ ∀ other : Block,
    contains other first = true → contains other second = true →
    ∀ point : Point, contains other point = contains block point)

def decode (code : Nat) : Block := (Fin.ofNat (code / 27), Fin.ofNat code)
def through (point : Point) : Block := decode (Data.throughCodes.getD point.val 0)

private theorem shapeDistinct : ∀ kind : Shape, (0 : Point) ≠ leftOffset kind ∧
    (0 : Point) ≠ rightOffset kind ∧ leftOffset kind ≠ rightOffset kind := by decide

private theorem relative_eq_iff (origin point delta : Point) :
    relative origin point = delta ↔ point = translate origin delta := by
  rw [← relative_equal origin point (translate origin delta), relative_translate]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem pairAtZero : ∀ second : Point, second ≠ 0 →
    contains (through second) 0 = true ∧ contains (through second) second = true ∧
    ∀ (kind : Shape) (origin : Point), contains (kind, origin) 0 = true →
      contains (kind, origin) second = true → ∀ point : Point,
        contains (kind, origin) point = contains (through second) point := by decide

theorem design_is_steiner : IsSteinerTripleSystem := by
  constructor
  · intro block
    let origin := block.2
    let left := leftOffset block.1
    let right := rightOffset block.1
    refine ⟨translate origin 0, translate origin left, translate origin right, ?_, ?_, ?_, ?_⟩
    · intro h
      exact (shapeDistinct block.1).1 (by simpa [left] using congrArg (relative origin) h)
    · intro h
      exact (shapeDistinct block.1).2.1 (by simpa [right] using congrArg (relative origin) h)
    · intro h
      exact (shapeDistinct block.1).2.2 (by simpa [left, right] using congrArg (relative origin) h)
    · intro point
      simp only [contains, Bool.or_eq_true, beq_iff_eq, relative_eq_iff, origin, left, right,
        or_assoc]
  · intro first second hne
    let diff := relative first second
    have hd : diff ≠ 0 := fun h => hne ((relative_eq_zero first second).mp h).symm
    obtain ⟨hzero, hdiff, huniq⟩ := pairAtZero diff hd
    refine ⟨move first (through diff), ?_, ?_, ?_⟩
    · simpa using hzero
    · simpa only [contains_move, diff] using hdiff
    · intro other hfirst hsecond point
      let back := move (inverse first) other
      have rootMem : contains back 0 = true := by simpa [back] using hfirst
      have diffMem : contains back diff = true := by simpa [back, diff] using hsecond
      have hu := huniq back.1 back.2 rootMem diffMem (relative first point)
      change contains back (relative first point) = _ at hu
      simpa [back] using hu

def unpack : Nat → Nat → List Block
  | 0, _ => []
  | count + 1, packed => decode (packed % 256) :: unpack count (packed / 256)

def row (left right : Point) : List Block :=
  let index := (right.val - 1) * (right.val - 2) / 2 + (left.val - 1)
  unpack 8 (Data.packedRows.getD index 0)

def occurrences (cover : List Block) (point : Point) : Nat :=
  cover.countP (fun block => contains block point)

def CoversDeletion (cover : List Block) (first second third : Point) : Prop :=
  cover.length = 8 ∧ ∀ point : Point, occurrences cover point =
    if point = first ∨ point = second ∨ point = third then 0 else 1

private def oneBit (point : Point) : Nat := 1 <<< point.val

private theorem oneBit_mem (point query : Point) :
    (oneBit point).testBit query.val = (query == point) := by
  apply Bool.eq_iff_iff.mpr
  simp only [oneBit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq, Fin.ext_iff]
  omega

private def blockMask (block : Block) : Nat :=
  oneBit block.2 ||| oneBit (translate block.2 (leftOffset block.1)) |||
    oneBit (translate block.2 (rightOffset block.1))

private theorem blockMask_mem (block : Block) (point : Point) :
    (blockMask block).testBit point.val = contains block point := by
  apply Bool.eq_iff_iff.mpr
  simp only [blockMask, contains, Nat.testBit_or, Bool.or_eq_true, oneBit_mem,
    beq_iff_eq, relative_eq_iff, translate_zero]

private def fill : List Block → Nat → Bool
  | [], used => used == 2 ^ 27 - 1
  | block :: rest, used => ((used &&& blockMask block) == 0) && fill rest (used ||| blockMask block)

private theorem fill_sound (cover : List Block) (used : Nat) (done : fill cover used = true)
    (point : Point) : occurrences cover point = if used.testBit point.val then 0 else 1 := by
  induction cover generalizing used with
  | nil =>
    have h : used = 2 ^ 27 - 1 := by simpa only [fill, beq_iff_eq] using done
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [occurrences, point.isLt]
  | cons block rest ih =>
    obtain ⟨disjoint, complete⟩ := (Bool.and_eq_true ..).mp done
    have h : used &&& blockMask block = 0 := by simpa only [beq_iff_eq] using disjoint
    have hb := congrArg (fun mask : Nat => mask.testBit point.val) h
    change (used &&& blockMask block).testBit point.val = (0 : Nat).testBit point.val at hb
    simp only [Nat.testBit_and, Nat.zero_testBit, blockMask_mem] at hb
    have hr := ih _ complete
    simp only [Nat.testBit_or, blockMask_mem] at hr
    change (block :: rest).countP _ = _
    rw [List.countP_cons]
    change occurrences rest point + _ = _
    rw [hr]
    cases hu : used.testBit point.val <;> cases hm : contains block point <;> simp_all

private def checkRow (left right : Point) : Bool :=
  fill (row left right) (oneBit 0 ||| oneBit left ||| oneBit right)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem allRowsChecked : ∀ left right : Point, 0 < left.val → left.val < right.val →
    checkRow left right = true := by decide

private theorem rootedRows : ∀ left right : Point, 0 < left.val → left.val < right.val →
    ∀ point : Point, occurrences (row left right) point =
      if point = 0 ∨ point = left ∨ point = right then 0 else 1 := by
  intro left right hleft hright point
  have h := fill_sound _ _ (allRowsChecked left right hleft hright) point
  simpa only [Nat.testBit_or, oneBit_mem, Bool.or_eq_true, beq_iff_eq, or_assoc] using h

private theorem rootCover (left right : Point) (hl : left ≠ 0) (hr : right ≠ 0)
    (hd : left ≠ right) : ∃ cover, CoversDeletion cover 0 left right := by
  have hleft : 0 < left.val := by have h := hl; simp [Fin.ext_iff] at h; omega
  have hright : 0 < right.val := by have h := hr; simp [Fin.ext_iff] at h; omega
  by_cases h : left.val < right.val
  · exact ⟨row left right, rfl, rootedRows left right hleft h⟩
  · have hlt : right.val < left.val := by
      have hne : left.val ≠ right.val := fun hh => hd (Fin.ext hh)
      omega
    refine ⟨row right left, rfl, fun point => ?_⟩
    simpa [or_comm, or_left_comm, or_assoc] using rootedRows right left hright hlt point

private theorem occurrences_move (cover : List Block) (origin point : Point) :
    occurrences (cover.map (move origin)) point = occurrences cover (relative origin point) := by
  simp only [occurrences, List.countP_map, Function.comp_def, contains_move]

theorem every_three_point_deletion (first second third : Point)
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third) :
    ∃ cover, CoversDeletion cover first second third := by
  have hs : relative first second ≠ 0 := fun h => hfs ((relative_eq_zero first second).mp h).symm
  have ht : relative first third ≠ 0 := fun h => hft ((relative_eq_zero first third).mp h).symm
  have hd : relative first second ≠ relative first third := fun h => hst ((relative_equal ..).mp h)
  obtain ⟨cover, hlen, hcover⟩ := rootCover _ _ hs ht hd
  refine ⟨cover.map (move first), by simpa using hlen, fun point => ?_⟩
  rw [occurrences_move]
  simpa only [relative_eq_zero, relative_equal] using hcover (relative first point)

def IsOrdering (order : Point → Point) : Prop :=
  (∀ i j, order i = order j → i = j) ∧ ∀ point, ∃ i, order i = point

def InInterval (order : Point → Point) (lo hi : Nat) (point : Point) : Prop :=
  ∃ position : Point, lo ≤ position.val ∧ position.val < hi ∧ order position = point

def PartitionsInterval (order : Point → Point) (lo hi : Nat) (cover : List Block) : Prop :=
  ∀ point, (InInterval order lo hi point → occurrences cover point = 1) ∧
    (¬ InInterval order lo hi point → occurrences cover point = 0)

def Sequenceable : Prop := ∃ order : Point → Point, IsOrdering order ∧
  ∀ (lo hi : Nat) (cover : List Block), lo < hi → hi ≤ 27 → hi - lo < 27 →
    ¬ PartitionsInterval order lo hi cover

theorem every_ordering_has_partitioned_suffix (order : Point → Point) (ho : IsOrdering order) :
    ∃ cover, cover.length = 8 ∧ PartitionsInterval order 3 27 cover := by
  have h01 : order 0 ≠ order 1 := fun h => (by decide : (0 : Point) ≠ 1) (ho.1 _ _ h)
  have h02 : order 0 ≠ order 2 := fun h => (by decide : (0 : Point) ≠ 2) (ho.1 _ _ h)
  have h12 : order 1 ≠ order 2 := fun h => (by decide : (1 : Point) ≠ 2) (ho.1 _ _ h)
  obtain ⟨cover, hlen, hc⟩ := every_three_point_deletion _ _ _ h01 h02 h12
  refine ⟨cover, hlen, fun point => ?_⟩
  have characterization : InInterval order 3 27 point ↔
      ¬ (point = order 0 ∨ point = order 1 ∨ point = order 2) := by
    constructor
    · rintro ⟨pos, hlo, _, rfl⟩ (h | h | h)
      · have e := congrArg Fin.val (ho.1 pos 0 h); change pos.val = 0 at e; omega
      · have e := congrArg Fin.val (ho.1 pos 1 h); change pos.val = 1 at e; omega
      · have e := congrArg Fin.val (ho.1 pos 2 h); change pos.val = 2 at e; omega
    · intro hf
      obtain ⟨pos, rfl⟩ := ho.2 point
      refine ⟨pos, ?_, pos.isLt, rfl⟩
      have h0 : pos.val ≠ 0 := fun h => hf (Or.inl (congrArg order (Fin.ext h : pos = 0)))
      have h1 : pos.val ≠ 1 := fun h => hf (Or.inr (Or.inl (congrArg order (Fin.ext h : pos = 1))))
      have h2 : pos.val ≠ 2 := fun h => hf (Or.inr (Or.inr (congrArg order (Fin.ext h : pos = 2))))
      omega
  constructor
  · intro hin
    simpa [characterization.mp hin] using hc point
  · intro hout
    have hf : point = order 0 ∨ point = order 1 ∨ point = order 2 := by
      by_cases h : point = order 0 ∨ point = order 1 ∨ point = order 2
      · exact h
      · exact False.elim (hout (characterization.mpr h))
    simpa [hf] using hc point

theorem nonsequenceable_STS27 : IsSteinerTripleSystem ∧ ¬ Sequenceable := by
  refine ⟨design_is_steiner, ?_⟩
  rintro ⟨order, ho, hseq⟩
  obtain ⟨cover, _, hcover⟩ := every_ordering_has_partitioned_suffix order ho
  exact hseq 3 27 cover (by decide) (by decide) (by decide) hcover

#print axioms design_is_steiner
#print axioms every_three_point_deletion
#print axioms nonsequenceable_STS27

end Steiner27

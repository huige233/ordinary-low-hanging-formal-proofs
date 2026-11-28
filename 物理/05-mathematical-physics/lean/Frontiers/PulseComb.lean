import Std

namespace PulseComb

abbrev Row := List Bool

structure Moments where
  mass : Int
  first : Int
  second : Int
  deriving DecidableEq, Repr

def sign (bit : Bool) : Int := if bit then 1 else -1

def moments : Row → Moments
  | [] => ⟨0, 0, 0⟩
  | bit :: tail =>
    let rest := moments tail
    ⟨sign bit + rest.mass, rest.first + rest.mass,
      rest.second + 2 * rest.first + rest.mass⟩

def Balanced (row : Row) : Prop := (moments row).mass = 0 ∧ (moments row).first = 0

instance (row : Row) : Decidable (Balanced row) := inferInstanceAs (Decidable (_ ∧ _))

private theorem moment_parities (row : Row) :
    (moments row).mass % 2 = (row.length : Int) % 2 ∧
    (moments row).first % 2 = ((row.length : Int) / 2) % 2 := by
  induction row with
  | nil => decide
  | cons bit tail ih =>
    cases bit <;> simp [moments, sign, List.length_cons] <;> omega

theorem balanced_length {row : Row} (balanced : Balanced row) : row.length % 4 = 0 := by
  obtain ⟨mass, first⟩ := balanced
  obtain ⟨parityMass, parityFirst⟩ := moment_parities row
  omega

theorem moments_append (left right : Row) :
    moments (left ++ right) =
      ⟨(moments left).mass + (moments right).mass,
       (moments left).first + (moments right).first + (left.length : Int) * (moments right).mass,
       (moments left).second + (moments right).second +
         2 * (left.length : Int) * (moments right).first +
         (left.length : Int) * (left.length : Int) * (moments right).mass⟩ := by
  induction left with
  | nil => simp [moments]
  | cons bit tail ih =>
    simp [moments, ih, List.length_cons]
    grind

def curvature (rows : List Row) : Int := (rows.map fun row => (moments row).second).sum

def clockSecond (stride phase : Int) : List Row → Int
  | [] => 0
  | row :: rest =>
    let jet := moments row
    phase * phase * jet.mass + 2 * phase * stride * jet.first + stride * stride * jet.second +
      clockSecond stride (phase + 1) rest

theorem clock_second_of_balanced (stride phase : Int) (rows : List Row)
    (balanced : ∀ row ∈ rows, Balanced row) :
    clockSecond stride phase rows = stride * stride * curvature rows := by
  induction rows generalizing phase with
  | nil => simp [clockSecond, curvature]
  | cons row rest ih =>
    obtain ⟨mass, first⟩ := balanced row (by simp)
    have tailBalanced : ∀ item ∈ rest, Balanced item := fun item hm => balanced item (by simp [hm])
    simp [clockSecond, curvature, mass, first, ih (phase + 1) tailBalanced, Int.mul_add]

def Feasible (channels ticks : Nat) : Prop :=
  ∃ (rounds extra : Nat) (rows : List Row), extra < channels ∧ ticks = channels * rounds + extra ∧
    rows.map List.length = List.replicate extra (rounds + 1) ++ List.replicate (channels - extra) rounds ∧
    (∀ row ∈ rows, Balanced row) ∧ curvature rows = 0

private def words : Nat → List Row
  | 0 => [[]]
  | size + 1 => (words size).flatMap fun row => [false :: row, true :: row]

private theorem mem_words (row : Row) (size : Nat) : row ∈ words size ↔ row.length = size := by
  induction size generalizing row with
  | zero => simp [words]
  | succ size ih =>
    cases row with
    | nil => simp [words]
    | cons bit tail => cases bit <;> simp [words, ih]

private theorem four_curvature {row : Row} (size : row.length = 4) (balanced : Balanced row) :
    (moments row).second % 8 = 4 := by
  have check : (words 4).all (fun value => !decide (Balanced value) || (moments value).second % 8 == 4) = true := by decide +kernel
  have result := List.all_eq_true.mp check row ((mem_words row 4).mpr size)
  simpa [balanced] using result

private theorem four_curvature_sum (rows : List Row)
    (hs : ∀ row ∈ rows, row.length = 4 ∧ Balanced row) :
    curvature rows % 8 = (4 * (rows.length : Int)) % 8 := by
  induction rows with
  | nil => decide
  | cons row rest ih =>
    obtain ⟨size, bal⟩ := hs row (by simp)
    have head := four_curvature size bal
    have tail := ih (fun value hm => hs value (by simp [hm]))
    simp [curvature, List.length_cons] at tail ⊢
    omega

private def eight : Row := [true,false,false,true,false,true,true,false]
private def twelve : Row := [true,false,true,false,false,false,true,true,true,false,true,false]

private def longRow : Nat → Row
  | 0 => eight
  | 1 => twelve
  | blocks + 2 => eight ++ longRow blocks

private theorem longRow_spec (blocks : Nat) :
    (longRow blocks).length = 4 * (blocks + 2) ∧ moments (longRow blocks) = ⟨0,0,0⟩ := by
  match blocks with
  | 0 => decide
  | 1 => decide
  | blocks + 2 =>
    obtain ⟨size, jet⟩ := longRow_spec blocks
    have eightJet : moments eight = ⟨0,0,0⟩ := by decide
    have eightSize : eight.length = 8 := by decide
    simp [longRow, moments_append, eightJet, eightSize, size, jet] <;> omega

private def fourPlus : Row := [true,false,false,true]
private def fourMinus : Row := [false,true,true,false]

private def pairedRows : Nat → List Row
  | 0 => []
  | pairs + 1 => fourPlus :: fourMinus :: pairedRows pairs

private theorem paired_spec (pairs : Nat) :
    (pairedRows pairs).map List.length = List.replicate (2 * pairs) 4 ∧
    (∀ row ∈ pairedRows pairs, Balanced row) ∧ curvature (pairedRows pairs) = 0 := by
  induction pairs with
  | zero => simp [pairedRows, curvature]
  | succ pairs ih =>
    obtain ⟨sizes, bal, curv⟩ := ih
    have sizes' : 2 * (pairs+1) = (2*pairs+1)+1 := by omega
    have pbal : Balanced fourPlus := by decide
    have mbal : Balanced fourMinus := by decide
    simp [pairedRows, sizes, sizes', List.replicate_succ, fourPlus, fourMinus, Balanced] at pbal mbal ⊢
    simp [curvature] at curv ⊢
    exact ⟨⟨pbal, mbal, bal⟩, by simp [moments, sign, curv]⟩

theorem length_spectrum {channels ticks : Nat} (positiveChannels : 0 < channels) (positiveTicks : 0 < ticks) :
    Feasible channels ticks ↔ ∃ blocks : Nat, ticks = channels * (4 * blocks) ∧
      (2 ≤ blocks ∨ (blocks = 1 ∧ channels % 2 = 0)) := by
  constructor
  · rintro ⟨rounds, extra, rows, tailSmall, size, geometry, balanced, curvatureZero⟩
    have smallRow : rounds ∈ rows.map List.length := by
      rw [geometry]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp smallRow
    have fourDiv := balanced_length (balanced row member)
    have noExtra : extra = 0 := by
      apply Classical.byContradiction
      intro h
      have bigRow : row.length + 1 ∈ rows.map List.length := by
        rw [geometry]
        exact List.mem_append_left _ (List.mem_replicate.mpr ⟨h, rfl⟩)
      obtain ⟨other, hm, hs⟩ := List.mem_map.mp bigRow
      have := balanced_length (balanced other hm)
      omega
    subst extra
    simp at size geometry
    let blocks := row.length / 4
    have sizeRow : row.length = 4 * blocks := by dsimp [blocks]; omega
    refine ⟨blocks, by simpa only [← sizeRow] using size, ?_⟩
    have blocksPos : blocks ≠ 0 := by
      intro eqZero
      simp [sizeRow, eqZero] at size
      omega
    by_cases large : 2 ≤ blocks
    · exact Or.inl large
    · have one : blocks = 1 := by omega
      have four : row.length = 4 := by omega
      have lengths := congrArg List.length geometry
      simp at lengths
      have rowSpec : ∀ item ∈ rows, item.length = 4 ∧ Balanced item := by
        intro item hm
        have occurs : item.length ∈ rows.map List.length := List.mem_map.mpr ⟨item, hm, rfl⟩
        rw [geometry] at occurs
        exact ⟨(List.mem_replicate.mp occurs).2.trans four, balanced item hm⟩
      have parity := four_curvature_sum rows rowSpec
      exact Or.inr ⟨one, by omega⟩
  · rintro ⟨blocks, rfl, large | ⟨rfl, even⟩⟩
    · obtain ⟨offset, rfl⟩ : ∃ offset, blocks = offset + 2 := ⟨blocks - 2, by omega⟩
      let row := longRow offset
      obtain ⟨size, jet⟩ := longRow_spec offset
      refine ⟨4 * (offset+2), 0, List.replicate channels row, positiveChannels, by simp, ?_, ?_, ?_⟩
      · simp [row, size]
      · intro candidate hm
        have equal := (List.mem_replicate.mp hm).2
        simp [equal, row, Balanced, jet]
      · have zeros (count : Nat) : (List.replicate count (0 : Int)).sum = 0 := by
          induction count with
          | zero => rfl
          | succ count ih => simp [List.replicate_succ, ih]
        simp [curvature, row, jet, zeros]
    · have channelsEq : 2 * (channels / 2) = channels := by omega
      obtain ⟨shape, bal, curv⟩ := paired_spec (channels / 2)
      exact ⟨4, 0, pairedRows (channels / 2), positiveChannels, by simp,
        by simpa [channelsEq] using shape, bal, curv⟩

structure ThreeRows where
  left : Row
  middle : Row
  right : Row
  deriving DecidableEq

def weave : Row → Row → Row → Row
  | first :: left, second :: middle, third :: right => first :: second :: third :: weave left middle right
  | _, _, _ => []

def ThreeRows.sequence (rows : ThreeRows) : Row := weave rows.left rows.middle rows.right

def pulses : Row → Nat
  | first :: second :: tail => (if first = second then 0 else 1) + pulses (second :: tail)
  | _ => 0

def ShortDesign (rows : ThreeRows) : Prop :=
  (rows.left.length = 8 ∧ Balanced rows.left) ∧ (rows.middle.length = 8 ∧ Balanced rows.middle) ∧
  (rows.right.length = 8 ∧ Balanced rows.right) ∧ curvature [rows.left, rows.middle, rows.right] = 0

private def shortDesigns : List ThreeRows := Id.run do
  let candidates := (words 8).filter fun row => decide (Balanced row)
  return candidates.flatMap fun left => candidates.flatMap fun middle =>
    (candidates.filter fun right => curvature [left, middle, right] == 0).map fun right => ⟨left, middle, right⟩

private theorem shortDesigns_complete (rows : ThreeRows) : rows ∈ shortDesigns ↔ ShortDesign rows := by
  rcases rows with ⟨left, middle, right⟩
  simp [shortDesigns, ShortDesign, mem_words, and_assoc, and_left_comm, and_comm]

def optimum : Row := weave eight eight eight

private theorem short_summary :
    shortDesigns.length = 56 ∧ shortDesigns.Nodup ∧
    (shortDesigns.filter fun rows => pulses rows.sequence == 5).length = 2 ∧
    shortDesigns.all (fun rows => decide (5 ≤ pulses rows.sequence ∧
      (pulses rows.sequence = 5 ↔ rows.sequence = optimum ∨ rows.sequence = optimum.map Bool.not))) = true := by
  set_option maxRecDepth 16384 in decide +kernel

theorem three_channel_optimum {rows : ThreeRows} (design : ShortDesign rows) :
    5 ≤ pulses rows.sequence ∧
    (pulses rows.sequence = 5 ↔ rows.sequence = optimum ∨ rows.sequence = optimum.map Bool.not) := by
  have check := List.all_eq_true.mp short_summary.2.2.2 rows ((shortDesigns_complete rows).mpr design)
  exact of_decide_eq_true check

theorem three_channel_census : ∃ designs : List ThreeRows, designs.Nodup ∧
    (∀ rows, rows ∈ designs ↔ ShortDesign rows) ∧ designs.length = 56 ∧
    (designs.filter fun rows => pulses rows.sequence == 5).length = 2 :=
  ⟨shortDesigns, short_summary.2.1, shortDesigns_complete, short_summary.1, short_summary.2.2.1⟩

def rowPhase (tick stride bias drift quadratic : Int) : Row → Int
  | [] => 0
  | bit :: tail => sign bit * (bias + quadratic * tick * tick) +
    rowPhase (tick + stride) stride (bias + drift) drift quadratic tail

theorem row_phase_moments (row : Row) (tick stride bias drift quadratic : Int) :
    rowPhase tick stride bias drift quadratic row =
    (bias + quadratic * tick * tick) * (moments row).mass +
    (drift + 2 * quadratic * tick * stride) * (moments row).first +
    quadratic * stride * stride * (moments row).second := by
  induction row generalizing tick bias with
  | nil => simp [rowPhase, moments]
  | cons bit tail ih => simp [rowPhase, moments, ih]; grind

def accumulatedPhase (tick stride : Int) (bias drift : Nat → Int) (quadratic : Int) : List Row → Int
  | [] => 0
  | row :: rest => rowPhase tick stride (bias 0) (drift 0) quadratic row +
    accumulatedPhase (tick + 1) stride (fun phase => bias (phase + 1))
      (fun phase => drift (phase + 1)) quadratic rest

private def profile (bias drift : Nat → Int) : List Row → Int
  | [] => 0
  | row :: rest => bias 0 * (moments row).mass + drift 0 * (moments row).first +
    profile (fun phase => bias (phase + 1)) (fun phase => drift (phase + 1)) rest

private theorem phase_split (rows : List Row) (tick stride : Int) (bias drift : Nat → Int) (quadratic : Int) :
    accumulatedPhase tick stride bias drift quadratic rows =
    profile bias drift rows + quadratic * clockSecond stride tick rows := by
  induction rows generalizing tick bias drift with
  | nil => simp [accumulatedPhase, profile, clockSecond]
  | cons row rest ih => simp [accumulatedPhase, profile, clockSecond, row_phase_moments, ih]; grind

private theorem zero_profile (rows : List Row) : profile (fun _ => 0) (fun _ => 0) rows = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [profile, ih]

private def extend (head : Int) (tail : Nat → Int) : Nat → Int
  | 0 => head
  | phase + 1 => tail phase

private theorem profile_iff (rows : List Row) :
    (∀ bias drift, profile bias drift rows = 0) ↔ ∀ row ∈ rows, Balanced row := by
  induction rows with
  | nil => simp [profile]
  | cons row rest ih =>
    constructor
    · intro null
      have mass := null (extend 1 (fun _ => 0)) (fun _ => 0)
      have first := null (fun _ => 0) (extend 1 (fun _ => 0))
      simp [profile, extend, zero_profile] at mass first
      have tail : ∀ bias drift, profile bias drift rest = 0 := by
        intro bias drift
        simpa [profile, extend] using null (extend 0 bias) (extend 0 drift)
      exact List.forall_mem_cons.mpr ⟨⟨mass, first⟩, ih.mp tail⟩
    · intro bal bias drift
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp bal
      obtain ⟨mass, first⟩ := head
      simp [profile, mass, first, ih.mpr tail]

theorem refocuses_iff_moments (channels : Nat) (positive : 0 < channels) (rows : List Row) :
    (∀ bias drift quadratic, accumulatedPhase 0 channels bias drift quadratic rows = 0) ↔
    (∀ row ∈ rows, Balanced row) ∧ curvature rows = 0 := by
  constructor
  · intro null
    have prof : ∀ bias drift, profile bias drift rows = 0 := by
      intro bias drift
      simpa [phase_split] using null bias drift 0
    have bal := (profile_iff rows).mp prof
    have second := null (fun _ => 0) (fun _ => 0) 1
    simp [phase_split, zero_profile, clock_second_of_balanced _ _ rows bal, Int.mul_eq_zero] at second
    exact ⟨bal, second.resolve_left (by omega)⟩
  · rintro ⟨bal, curv⟩ bias drift quadratic
    simp [phase_split, (profile_iff rows).mpr bal, clock_second_of_balanced _ _ rows bal, curv]

def Refocuses (channels ticks : Nat) : Prop :=
  ∃ (rounds extra : Nat) (rows : List Row), extra < channels ∧ ticks = channels * rounds + extra ∧
    rows.map List.length = List.replicate extra (rounds + 1) ++ List.replicate (channels - extra) rounds ∧
    ∀ bias drift quadratic, accumulatedPhase 0 channels bias drift quadratic rows = 0

theorem refocusing_lengths {channels ticks : Nat} (positiveChannels : 0 < channels) (positiveTicks : 0 < ticks) :
    Refocuses channels ticks ↔ ∃ blocks : Nat, ticks = channels * (4 * blocks) ∧
      (2 ≤ blocks ∨ (blocks = 1 ∧ channels % 2 = 0)) := by
  simpa only [Refocuses, Feasible, refocuses_iff_moments channels positiveChannels] using
    (length_spectrum positiveChannels positiveTicks)

def mismatches : Row → Row → Nat
  | first :: rest, next :: tail => (if first = next then 0 else 1) + mismatches rest tail
  | _, _ => 0

private theorem mismatches_self (row : Row) : mismatches row row = 0 := by
  induction row with
  | nil => rfl
  | cons bit tail ih => simp [mismatches, ih]

private def across (first : Row) : List Row → Nat
  | [] => 0
  | next :: tail => mismatches first next + across next tail

private def lastChannel (first : Row) : List Row → Row
  | [] => first
  | next :: tail => lastChannel next tail

def clockPulses (first : Row) (rest : List Row) : Nat :=
  across first rest + mismatches (lastChannel first rest) first.tail

def EightRow (row : Row) : Prop := row.length = 8 ∧ Balanced row

def eightOptimum : Row := eight

private def candidates := (words 8).filter fun row => decide (Balanced row)

private theorem candidate_iff (row : Row) : row ∈ candidates ↔ EightRow row := by
  simp [candidates, mem_words, EightRow]

private def PairFacts (first last : Row) : Prop :=
  (first ≠ last → 4 ≤ mismatches first last) ∧
  (mismatches first last + mismatches last first.tail ≤ 5 →
    ((0 ≤ (moments first).second ∧ 0 ≤ (moments last).second) ∨
     ((moments first).second ≤ 0 ∧ (moments last).second ≤ 0)) ∧
    ((moments first).second = 0 → (moments last).second = 0 →
      first = last ∧ (first = eightOptimum ∨ first = eightOptimum.map Bool.not) ∧
      mismatches first last + mismatches last first.tail = 5))

private instance (first last : Row) : Decidable (PairFacts first last) := by unfold PairFacts; infer_instance

private theorem pair_facts {first last : Row} (head : EightRow first) (back : EightRow last) : PairFacts first last := by
  have checked : candidates.all (fun left => candidates.all (fun right => decide (PairFacts left right))) = true := by
    set_option maxRecDepth 16384 in decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked _ ((candidate_iff _).mpr head)) _ ((candidate_iff _).mpr back))

private theorem last_member (first : Row) (rest : List Row) : lastChannel first rest ∈ first :: rest := by
  induction rest generalizing first with
  | nil => simp [lastChannel]
  | cons next tail ih => exact List.mem_cons_of_mem first (ih next)

private theorem low_walk (first : Row) (rest : List Row) (good : ∀ row ∈ first :: rest, EightRow row)
    (budget : across first rest ≤ 5) :
    across first rest = mismatches first (lastChannel first rest) ∧
      ∀ row ∈ first :: rest, row = first ∨ row = lastChannel first rest := by
  induction rest generalizing first with
  | nil => simp [across, lastChannel, mismatches_self]
  | cons next tail ih =>
    obtain ⟨head, tailGood⟩ := List.forall_mem_cons.mp good
    simp only [across] at budget ⊢
    simp only [lastChannel]
    obtain ⟨distance, members⟩ := ih next tailGood (by omega)
    by_cases same : first = next
    · subst first
      exact ⟨by simp [mismatches_self, distance], List.forall_mem_cons.mpr ⟨Or.inl rfl, members⟩⟩
    · have nextGood := tailGood next (by simp)
      have step := (pair_facts head nextGood).1 same
      have endIsNext : next = lastChannel next tail := by
        apply Classical.byContradiction
        intro different
        have := (pair_facts nextGood (tailGood _ (last_member next tail))).1 different
        omega
      rw [← endIsNext, mismatches_self] at distance
      refine ⟨by simp [distance, ← endIsNext], List.forall_mem_cons.mpr ⟨Or.inl rfl, ?_⟩⟩
      intro row hm
      exact Or.inr ((members row hm).elim (fun hr => hr.trans endIsNext) id)

private theorem signed_curvature (polarity : Int) (rows : List Row)
    (positive : ∀ row ∈ rows, 0 ≤ polarity * (moments row).second) :
    0 ≤ polarity * curvature rows ∧ (polarity * curvature rows = 0 →
      ∀ row ∈ rows, polarity * (moments row).second = 0) := by
  induction rows with
  | nil => simp [curvature]
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp positive
    obtain ⟨bound, zeros⟩ := ih tail
    have add : curvature (first :: rest) = (moments first).second + curvature rest := by simp [curvature]
    rw [add, Int.mul_add]
    exact ⟨by omega, fun total => List.forall_mem_cons.mpr ⟨by omega, zeros (by omega)⟩⟩

theorem eight_round_optimum (first : Row) (rest : List Row) (good : ∀ row ∈ first :: rest, EightRow row)
    (null : curvature (first :: rest) = 0) :
    5 ≤ clockPulses first rest ∧ (clockPulses first rest = 5 →
      (first = eightOptimum ∨ first = eightOptimum.map Bool.not) ∧ ∀ row ∈ rest, row = first) := by
  suffices low : clockPulses first rest ≤ 5 → clockPulses first rest = 5 ∧
      (first = eightOptimum ∨ first = eightOptimum.map Bool.not) ∧ ∀ row ∈ rest, row = first by
    exact ⟨by by_cases small : clockPulses first rest ≤ 5; have := (low small).1; omega; omega,
      fun atFive => (low (by omega)).2⟩
  intro small
  obtain ⟨distance, members⟩ := low_walk first rest good (by unfold clockPulses at small; omega)
  have exactCost : clockPulses first rest = mismatches first (lastChannel first rest) +
      mismatches (lastChannel first rest) first.tail := by simp [clockPulses, distance]
  obtain ⟨signs, classify⟩ := (pair_facts (good first (by simp)) (good _ (last_member first rest))).2 (exactCost ▸ small)
  have zeroRows : ∀ row ∈ first :: rest, (moments row).second = 0 := by
    rcases signs with pos | neg
    · have nonneg : ∀ row ∈ first :: rest, 0 ≤ 1 * (moments row).second := by
        intro row hm
        rcases members row hm with eq | eq <;> simp only [eq, Int.one_mul] <;> omega
      simpa using (signed_curvature 1 _ nonneg).2 (by simp [null])
    · have nonneg : ∀ row ∈ first :: rest, 0 ≤ (-1) * (moments row).second := by
        intro row hm
        rcases members row hm with eq | eq <;> simp only [eq, Int.neg_one_mul] <;> omega
      simpa using (signed_curvature (-1) _ nonneg).2 (by simp [null])
  obtain ⟨same, typeOfRow, five⟩ := classify (zeroRows first (by simp)) (zeroRows _ (last_member first rest))
  exact ⟨exactCost.trans five, typeOfRow, fun row hm =>
    (members row (List.mem_cons_of_mem first hm)).elim id (fun eq => eq.trans same.symm)⟩

theorem eight_round_attainment (more : Nat) (first : Row)
    (pattern : first = eightOptimum ∨ first = eightOptimum.map Bool.not) :
    (∀ row ∈ first :: List.replicate more first, EightRow row) ∧
    curvature (first :: List.replicate more first) = 0 ∧ clockPulses first (List.replicate more first) = 5 := by
  have facts : EightRow first ∧ (moments first).second = 0 ∧ mismatches first first.tail = 5 := by
    rcases pattern with h | h <;> subst first <;> unfold EightRow <;> decide
  have walk : across first (List.replicate more first) = 0 ∧ lastChannel first (List.replicate more first) = first ∧
      curvature (List.replicate more first) = 0 := by
    induction more with
    | zero => simp [across, lastChannel, curvature]
    | succ n ih =>
      have sum : curvature (first :: List.replicate n first) = (moments first).second + curvature (List.replicate n first) := by simp [curvature]
      simp [List.replicate_succ, across, lastChannel, mismatches_self, sum, ih, facts.2.1]
  have sum : curvature (first :: List.replicate more first) = (moments first).second + curvature (List.replicate more first) := by simp [curvature]
  refine ⟨List.forall_mem_cons.mpr ⟨facts.1, fun row hm => (List.mem_replicate.mp hm).2 ▸ facts.1⟩, ?_⟩
  simp [sum, facts, clockPulses, walk]

def clockSequence : Row → List Row → Row
  | [], _ => []
  | bit :: tail, rest =>
    bit :: (rest.filterMap List.head? ++ clockSequence tail (rest.map List.tail))

private def roundPulses (first : Row) : List Row → Nat
  | [] => 0
  | next :: tail => (if first.headD false = next.headD false then 0 else 1) + roundPulses next tail

private theorem round_heads (rest : List Row) (nonempty : ∀ row ∈ rest, row ≠ []) :
    rest.filterMap List.head? = rest.map (fun row => row.headD false) := by
  induction rest with
  | nil => rfl
  | cons next tail ih =>
    obtain ⟨head, others⟩ := List.forall_mem_cons.mp nonempty
    cases next with
    | nil => exact (head rfl).elim
    | cons bit bits => simp [List.filterMap, ih others]

private theorem pulses_round (first : Row) (rest : List Row) (suffix : Row) :
    pulses (first.headD false :: (rest.map (fun row => row.headD false) ++ suffix)) =
      roundPulses first rest + pulses ((lastChannel first rest).headD false :: suffix) := by
  induction rest generalizing first with
  | nil => simp [roundPulses, lastChannel]
  | cons next tail ih =>
    simp only [List.map_cons, List.cons_append, pulses, roundPulses, lastChannel]
    rw [ih next, Nat.add_assoc]

private theorem across_round (first : Row) (rest : List Row) (nonempty : ∀ row ∈ first :: rest, row ≠ []) :
    across first rest = roundPulses first rest + across first.tail (rest.map List.tail) := by
  induction rest generalizing first with
  | nil => rfl
  | cons next tail ih =>
    obtain ⟨head, others⟩ := List.forall_mem_cons.mp nonempty
    have nextNonempty := others next (by simp)
    have edge : mismatches first next = (if first.headD false = next.headD false then 0 else 1) +
        mismatches first.tail next.tail := by
      cases first <;> cases next <;> simp_all [mismatches]
    simp only [across, roundPulses, List.map_cons]
    rw [edge, ih next others]
    omega

private theorem last_channel_tail (first : Row) (rest : List Row) :
    lastChannel first.tail (rest.map List.tail) = (lastChannel first rest).tail := by
  induction rest generalizing first with
  | nil => rfl
  | cons next tail ih => exact ih next

private theorem across_empty (first : Row) (rest : List Row) (empty : ∀ row ∈ first :: rest, row = []) :
    across first rest = 0 := by
  induction rest generalizing first with
  | nil => rfl
  | cons next tail ih =>
    obtain ⟨head, others⟩ := List.forall_mem_cons.mp empty
    simp [across, head, mismatches, ih next others]

private theorem mismatches_nil_right (row : Row) : mismatches row [] = 0 := by cases row <;> rfl

private theorem round_seam (last tail : Row) (rest : List Row) (present : last ≠ []) :
    pulses (last.headD false :: clockSequence tail rest) + mismatches last.tail tail.tail =
      mismatches last tail + pulses (clockSequence tail rest) := by
  cases last with
  | nil => exact (present rfl).elim
  | cons bit lastBits =>
    cases tail with
    | nil => simp [clockSequence, pulses, mismatches_nil_right]
    | cons head bits =>
      change (if bit = head then 0 else 1) + pulses (clockSequence (head :: bits) rest) +
          mismatches lastBits bits = ((if bit = head then 0 else 1) + mismatches lastBits bits) +
          pulses (clockSequence (head :: bits) rest)
      omega

theorem clock_sequence_pulses (first : Row) (rest : List Row)
    (sizes : ∀ row ∈ rest, row.length = first.length) :
    pulses (clockSequence first rest) = clockPulses first rest := by
  induction first generalizing rest with
  | nil =>
    have empty : ∀ row ∈ ([] : Row) :: rest, row = [] :=
      List.forall_mem_cons.mpr ⟨rfl, fun row hm => List.eq_nil_of_length_eq_zero (sizes row hm)⟩
    simp [clockSequence, pulses, clockPulses, across_empty _ _ empty, mismatches_nil_right]
  | cons bit tail ih =>
    have others : ∀ row ∈ rest, row ≠ [] := by
      intro row hm eq
      have := sizes row hm
      simp [eq] at this
    have nonempty : ∀ row ∈ (bit :: tail) :: rest, row ≠ [] :=
      List.forall_mem_cons.mpr ⟨List.cons_ne_nil bit tail, others⟩
    have sizesTail : ∀ row ∈ rest.map List.tail, row.length = tail.length := by
      intro row hm
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp hm
      simp [List.length_tail, sizes original member]
    have count := ih (rest.map List.tail) sizesTail
    unfold clockPulses at count
    have lastTail := last_channel_tail (bit :: tail) rest
    simp only [List.tail_cons] at lastTail
    rw [lastTail] at count
    have boundary := round_seam (lastChannel (bit :: tail) rest) tail (rest.map List.tail)
      (nonempty _ (last_member _ _))
    rw [clockSequence, round_heads rest others]
    change pulses ((bit :: tail).headD false :: _) = _
    rw [pulses_round, clockPulses, across_round _ _ nonempty]
    simp only [List.tail_cons]
    omega

theorem eight_round_sequence_optimum (first : Row) (rest : List Row)
    (good : ∀ row ∈ first :: rest, EightRow row) (null : curvature (first :: rest) = 0) :
    5 ≤ pulses (clockSequence first rest) ∧ (pulses (clockSequence first rest) = 5 ↔
      (first = eightOptimum ∨ first = eightOptimum.map Bool.not) ∧ ∀ row ∈ rest, row = first) := by
  have sizes : ∀ row ∈ rest, row.length = first.length := fun row hm =>
    (good row (List.mem_cons_of_mem first hm)).1.trans (good first (by simp)).1.symm
  rw [clock_sequence_pulses first rest sizes]
  obtain ⟨bound, classify⟩ := eight_round_optimum first rest good null
  refine ⟨bound, classify, ?_⟩
  rintro ⟨pattern, same⟩
  calc
    clockPulses first rest = clockPulses first (List.replicate rest.length first) :=
      congrArg (clockPulses first) (List.eq_replicate_of_mem same)
    _ = 5 := (eight_round_attainment rest.length first pattern).2.2

end PulseComb

import Frontiers.PulseComb

namespace Frontiers.CubicClock

open PulseComb

def third : Row → Int
  | [] => 0
  | _ :: tail => third tail + 3 * (moments tail).second + 3 * (moments tail).first + (moments tail).mass

def rowCube (tick stride : Int) : Row → Int
  | [] => 0
  | bit :: tail => sign bit * tick * tick * tick + rowCube (tick + stride) stride tail

theorem row_cube_moments (row : Row) (tick stride : Int) :
    rowCube tick stride row = tick^3 * (moments row).mass + 3*tick^2*stride*(moments row).first +
      3*tick*stride^2*(moments row).second + stride^3*third row := by
  induction row generalizing tick with
  | nil => simp [rowCube, moments, third]
  | cons bit tail ih => simp only [rowCube, third, moments, ih]; grind

def clockCube (stride phase : Int) : List Row → Int
  | [] => 0
  | row :: tail => rowCube phase stride row + clockCube stride (phase+1) tail

def cubicMoment (stride phase : Int) : List Row → Int
  | [] => 0
  | row :: tail => stride * third row + 3*phase*(moments row).second + cubicMoment stride (phase+1) tail

theorem clock_cube_balanced (rows : List Row) (stride phase : Int) (bal : ∀ row ∈ rows, Balanced row) :
    clockCube stride phase rows = stride^2 * cubicMoment stride phase rows := by
  induction rows generalizing phase with
  | nil => simp [clockCube, cubicMoment]
  | cons row tail ih =>
    obtain ⟨⟨mass, first⟩, rest⟩ := List.forall_mem_cons.mp bal
    simp only [clockCube, row_cube_moments, mass, first, ih (phase+1) rest, cubicMoment]
    grind

def phaseResponse (channels : Nat) (rows : List Row) (bias drift : Nat → Int) (square cube : Int) : Int :=
  accumulatedPhase 0 channels bias drift square rows + cube * clockCube channels 0 rows

def Refocuses (q : Nat) (rows : List Row) : Prop := ∀ bias drift square cube, phaseResponse q rows bias drift square cube = 0

theorem refocuses_iff_moments {q : Nat} (positive : 0 < q) (rows : List Row) : Refocuses q rows ↔
    (∀ row ∈ rows, Balanced row) ∧ curvature rows = 0 ∧ cubicMoment q 0 rows = 0 := by
  constructor
  · intro refocus
    have quad : ∀ bias drift square, accumulatedPhase 0 q bias drift square rows = 0 := by
      intro bias drift square
      simpa [phaseResponse] using refocus bias drift square 0
    obtain ⟨bal, curv⟩ := (PulseComb.refocuses_iff_moments q positive rows).mp quad
    have cube := refocus (fun _ => 0) (fun _ => 0) 0 1
    have nonzero : q ≠ 0 := by omega
    simpa [phaseResponse, quad, clock_cube_balanced rows _ _ bal, Int.mul_eq_zero, nonzero,
      Int.pow_succ] using (show (∀ row ∈ rows, Balanced row) ∧ curvature rows = 0 ∧
        phaseResponse q rows (fun _ => 0) (fun _ => 0) 0 1 = 0 from ⟨bal, curv, cube⟩)
  · rintro ⟨bal, curv, cube⟩ bias drift square cubic
    have quad := (PulseComb.refocuses_iff_moments q positive rows).mpr ⟨bal,curv⟩
    simp [phaseResponse, quad, clock_cube_balanced rows _ _ bal, cube]

def Feasible (q ticks : Nat) : Prop :=
  ∃ (rounds extra : Nat) (rows : List Row), extra < q ∧ ticks = q*rounds+extra ∧
    rows.map List.length = List.replicate extra (rounds+1) ++ List.replicate (q-extra) rounds ∧ Refocuses q rows

def Rectangle (q n : Nat) : Prop := ∃ rows : List Row, rows.length = q ∧
  (∀ row ∈ rows, row.length = n ∧ Balanced row) ∧ curvature rows = 0 ∧ cubicMoment q 0 rows = 0

theorem rectangular_reduction {q ticks : Nat} (positive : 0 < q) : Feasible q ticks ↔
    ∃ blocks : Nat, ticks = q * (4*blocks) ∧ Rectangle q (4*blocks) := by
  constructor
  · rintro ⟨rounds, extra, rows, small, ticksEq, geometry, physical⟩
    obtain ⟨bal, curv, cube⟩ := (refocuses_iff_moments positive rows).mp physical
    have smallRow : rounds ∈ rows.map List.length := by
      rw [geometry]; exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    obtain ⟨first, member, size⟩ := List.mem_map.mp smallRow
    have multiple := balanced_length (bal first member)
    have noExtra : extra = 0 := by
      apply Classical.byContradiction
      intro hn
      have bigRow : rounds+1 ∈ rows.map List.length := by
        rw [geometry]; exact List.mem_append_left _ (List.mem_replicate.mpr ⟨hn,rfl⟩)
      obtain ⟨other, hm, hs⟩ := List.mem_map.mp bigRow
      have := balanced_length (bal other hm)
      omega
    subst extra
    simp at geometry ticksEq
    have lengths := congrArg List.length geometry
    simp at lengths
    have shape : rounds = 4*(rounds/4) := by omega
    refine ⟨rounds/4, by simpa only [← shape] using ticksEq, rows, lengths, ?_, curv, cube⟩
    intro row hm
    have occurs : row.length ∈ rows.map List.length := List.mem_map.mpr ⟨row,hm,rfl⟩
    rw [geometry] at occurs
    exact ⟨(List.mem_replicate.mp occurs).2.trans shape,bal row hm⟩
  · rintro ⟨blocks, ticksEq, rows, count, sizes, curv, cube⟩
    refine ⟨4*blocks, 0, rows, positive, by simpa using ticksEq, ?_,
      (refocuses_iff_moments positive rows).mpr ⟨fun row hm => (sizes row hm).2, curv, cube⟩⟩
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
    apply List.eq_replicate_iff.mpr
    refine ⟨by simpa using count, ?_⟩
    intro size member
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp member
    exact (sizes row hm).1

private def words : Nat → List Row
  | 0 => [[]]
  | n+1 => (words n).flatMap fun row => [true :: row, false :: row]

private theorem mem_words (row : Row) (n : Nat) : row ∈ words n ↔ row.length = n := by
  induction n generalizing row with
  | zero => simp [words]
  | succ n ih => cases row with
    | nil => simp [words]
    | cons bit tail => cases bit <;> simp [words, ih]

private theorem four_row (row : Row) (size : row.length = 4) (bal : Balanced row) :
    (moments row).second = 4*sign (row.headD false) ∧ third row = 18*sign (row.headD false) := by
  have check : (words 4).all (fun item => decide (Balanced item →
      (moments item).second = 4*sign (item.headD false) ∧ third item = 18*sign (item.headD false))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp check row ((mem_words row 4).mpr size))) bal

private def polarities (rows : List Row) : Row := rows.map (fun row => row.headD false)

private theorem four_moments (rows : List Row) (q phase : Int) (spec : ∀ row ∈ rows, row.length = 4 ∧ Balanced row) :
    curvature rows = 4*(moments (polarities rows)).mass ∧ cubicMoment q phase rows =
      (18*q+12*phase)*(moments (polarities rows)).mass + 12*(moments (polarities rows)).first := by
  induction rows generalizing phase with
  | nil => simp [curvature, cubicMoment, polarities, moments]
  | cons row tail ih =>
    obtain ⟨⟨size,bal⟩,rest⟩ := List.forall_mem_cons.mp spec
    obtain ⟨square,cube⟩ := four_row row size bal
    obtain ⟨curv,total⟩ := ih (phase+1) rest
    have add : curvature (row :: tail) = (moments row).second + curvature tail := by simp [curvature]
    simp only [polarities, List.map_cons, moments] at curv total ⊢
    rw [add, cubicMoment, square, cube, curv, total]
    grind

theorem four_rounds_iff_balanced (q : Nat) (positive : 0 < q) (rows : List Row)
    (spec : ∀ row ∈ rows, row.length = 4 ∧ Balanced row) :
    Refocuses q rows ↔ Balanced (rows.map fun row => row.headD false) := by
  obtain ⟨curv,cube⟩ := four_moments rows q 0 spec
  have bal : ∀ row ∈ rows, Balanced row := fun row hm => (spec row hm).2
  rw [refocuses_iff_moments positive rows]
  change _ ↔ (moments (polarities rows)).mass = 0 ∧ (moments (polarities rows)).first = 0
  constructor
  · rintro ⟨_,zero,other⟩
    have mass : (moments (polarities rows)).mass = 0 := by omega
    simp [mass] at cube
    exact ⟨mass, by omega⟩
  · rintro ⟨mass,first⟩
    exact ⟨bal,by simp [curv,mass],by simp [cube,mass,first]⟩

private theorem row_residues (blocks : Nat) (row : Row) (size : row.length = 4*blocks) :
    ((moments row).second - (moments row).first)%4 = 0 ∧
    (third row - (moments row).first)%12 = (6*(blocks:Int))%12 := by
  induction blocks generalizing row with
  | zero => have eq : row = [] := List.eq_nil_of_length_eq_zero (by omega); subst row; decide
  | succ blocks ih =>
    obtain ⟨a,b,c,d,tail,rfl⟩ : ∃ a b c d tail, row = a :: b :: c :: d :: tail := by
      cases row with
      | nil => simp at size; omega
      | cons a tail => cases tail with
        | nil => simp at size; omega
        | cons b tail => cases tail with
          | nil => simp at size; omega
          | cons c tail => cases tail with
            | nil => simp at size; omega
            | cons d tail => exact ⟨a,b,c,d,tail,rfl⟩
    simp only [List.length_cons] at size
    have prev := ih tail (by omega)
    cases c <;> cases d <;> simp only [moments,third,sign, Bool.false_eq_true, ↓reduceIte, Int.natCast_succ] <;> omega

private theorem cubic_residues (blocks : Nat) (q phase : Int) (rows : List Row)
    (spec : ∀ row ∈ rows, row.length = 4*blocks ∧ Balanced row) (oddQ : q%2=1) (oddB : blocks%2=1) :
    (cubicMoment q phase rows)%12 = (6*(rows.length:Int))%12 := by
  induction rows generalizing phase with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨⟨size,_,first⟩,rest⟩ := List.forall_mem_cons.mp spec
    obtain ⟨square,cube⟩ := row_residues blocks row size
    simp [first] at square cube
    have evenA : (moments row).second = 4*((moments row).second/4) := by omega
    have oddC : third row = 12*(third row/12)+6 := by omega
    have odd : q = 2*(q/2)+1 := by omega
    have term : q*third row + 3*phase*(moments row).second =
        12*(q*(third row/12) + q/2 + phase*((moments row).second/4))+6 := by grind
    have prev := ih (phase+1) rest
    simp only [cubicMoment,List.length_cons,Int.natCast_succ,term]
    omega

theorem odd_channels_obstruction {q blocks : Nat} (oddQ : q%2=1) (rect : Rectangle q (4*blocks)) : blocks%2=0 := by
  obtain ⟨rows,count,spec,_,zero⟩ := rect
  apply Classical.byContradiction
  intro h
  have res := cubic_residues blocks q 0 rows spec (by omega) (by omega)
  rw [zero,count] at res
  omega

private theorem four_necessity {q : Nat} (positive : 0 < q) (rect : Rectangle q 4) : q%4 = 0 := by
  obtain ⟨rows,count,spec,curv,cube⟩ := rect
  have phys := (refocuses_iff_moments positive rows).mpr ⟨fun row hm => (spec row hm).2,curv,cube⟩
  have := balanced_length ((four_rounds_iff_balanced q positive rows spec).mp phys)
  simpa [count] using this

private theorem eight_singleton : ¬ Rectangle 1 8 := by
  rintro ⟨rows,count,spec,curv,cube⟩
  obtain ⟨row,rfl⟩ : ∃ row, rows = [row] := List.length_eq_one_iff.mp count
  obtain ⟨size,bal⟩ := spec row (by simp)
  have check : (words 8).all (fun item => decide (Balanced item → (moments item).second = 0 → third item ≠ 0)) = true := by decide +kernel
  have neg := (of_decide_eq_true (List.all_eq_true.mp check row ((mem_words row 8).mpr size))) bal
  simp [curvature] at curv
  simp [cubicMoment] at cube
  exact neg curv cube

private theorem sign_not (bit : Bool) : sign (!bit) = -sign bit := by cases bit <;> decide

private theorem negate_moments (row : Row) :
    moments (row.map Bool.not) = ⟨-(moments row).mass, -(moments row).first, -(moments row).second⟩ ∧
    third (row.map Bool.not) = -third row := by
  induction row with
  | nil => decide
  | cons bit tail ih => simp [moments, third, ih, sign_not]; grind

private theorem cube_append (left right : Row) (tick : Int) :
    rowCube tick 1 (left ++ right) = rowCube tick 1 left + rowCube (tick + left.length) 1 right := by
  induction left generalizing tick with
  | nil => simp [rowCube]
  | cons bit tail ih =>
    simp only [List.cons_append, rowCube, ih, List.length_cons, Int.natCast_succ]
    have shift : tick + 1 + (tail.length : Int) = tick + ((tail.length : Int) + 1) := by omega
    rw [shift]; omega

private def Flat (n : Nat) (row : Row) := row.length = n ∧ moments row = ⟨0,0,0⟩
private def Full (n : Nat) (row : Row) := Flat n row ∧ third row = 0
private instance (n : Nat) (row : Row) : Decidable (Flat n row) := inferInstanceAs (Decidable (_ ∧ _))

private theorem flat_append {n m : Nat} {left right : Row} (a : Flat n left) (b : Flat m right) :
    Flat (n+m) (left ++ right) ∧ third (left ++ right) = third left + third right := by
  refine ⟨⟨by simp [a.1,b.1],by simp [moments_append,a.2,b.2]⟩, ?_⟩
  simpa [row_cube_moments,b.2] using cube_append left right 0

private def seedEight : Row := [true,false,false,true,false,true,true,false]
private def seedTwelve : Row := [true,false,true,false,false,false,true,true,true,false,true,false]

private theorem flat_rows (offset : Nat) : ∃ row, Flat (4*(offset+2)) row := by
  match offset with
  | 0 => exact ⟨seedEight,by decide +kernel⟩
  | 1 => exact ⟨seedTwelve,by decide +kernel⟩
  | offset+2 =>
    obtain ⟨tail,spec⟩ := flat_rows offset
    have first : Flat 8 seedEight := by decide +kernel
    have eq : 4*(offset+2+2) = 8+4*(offset+2) := by omega
    exact ⟨seedEight ++ tail, eq ▸ (flat_append first spec).1⟩

private theorem flat_double {n : Nat} {row : Row} (spec : Flat n row) : Full (n+n) (row ++ row.map Bool.not) := by
  obtain ⟨neg,cube⟩ := negate_moments row
  have flip : Flat n (row.map Bool.not) := ⟨by simp [spec.1],by simp [neg,spec.2]⟩
  obtain ⟨both,add⟩ := flat_append spec flip
  exact ⟨both,by omega⟩

private theorem full_rows (offset : Nat) : ∃ row, Full (8*(offset+2)) row := by
  match offset with
  | 0 => exact ⟨_,flat_double (show Flat 8 seedEight by decide +kernel)⟩
  | 1 => exact ⟨_,flat_double (show Flat 12 seedTwelve by decide +kernel)⟩
  | offset+2 =>
    obtain ⟨tail,flat,zero⟩ := full_rows offset
    obtain ⟨first,firstZero⟩ := flat_double (show Flat 8 seedEight by decide +kernel)
    obtain ⟨joined,add⟩ := flat_append first flat
    have eq : 8*(offset+2+2) = (8+8)+8*(offset+2) := by omega
    exact ⟨_,eq ▸ joined,by omega⟩

private def Tile (count n : Nat) : Prop := ∃ rows : List Row, rows.length = count ∧
  (∀ row ∈ rows, row.length = n ∧ Balanced row) ∧ curvature rows = 0 ∧ ∀ q phase, cubicMoment q phase rows = 0

private theorem tile_realizes {count n} (witness : Tile count n) : Rectangle count n := by
  obtain ⟨rows,size,spec,curv,cube⟩ := witness
  exact ⟨rows,size,spec,curv,cube count 0⟩

private theorem cubic_append (left right : List Row) (q phase : Int) :
    cubicMoment q phase (left ++ right) = cubicMoment q phase left + cubicMoment q (phase + left.length) right := by
  induction left generalizing phase with
  | nil => simp [cubicMoment]
  | cons row tail ih =>
    simp only [List.cons_append, cubicMoment, ih, List.length_cons, Int.natCast_succ]
    have shift : phase + 1 + (tail.length : Int) = phase + ((tail.length : Int) + 1) := by omega
    rw [shift]; omega

private theorem join_tiles {a b n} (left : Tile a n) (right : Tile b n) : Tile (a+b) n := by
  obtain ⟨first,size,front,curv,cube⟩ := left
  obtain ⟨last,len,back,square,other⟩ := right
  refine ⟨first++last,by simp [size,len],fun row h => (List.mem_append.mp h).elim (front row) (back row),?_,?_⟩
  · have add (left right : List Int) : (left++right).sum = left.sum + right.sum := by
      induction left with | nil => simp | cons value tail ih => simp [ih, Int.add_assoc]
    simp [curvature,List.map_append,add] at curv square ⊢
    omega
  · intro q phase; simp [cubic_append,cube,other]

private theorem repeat_tile (copies : Nat) {count n} (tile : Tile count n) : Tile (copies*count) n := by
  induction copies with
  | zero => exact ⟨[],by simp,by simp,by decide,fun _ _ => rfl⟩
  | succ copies ih => simpa only [Nat.succ_mul] using join_tiles ih tile

private theorem pair_tile {n : Nat} {row : Row} (flat : Flat n row) : Tile 2 n := by
  obtain ⟨neg,other⟩ := negate_moments row
  refine ⟨[row,row.map Bool.not],rfl,?_,?_,?_⟩
  · simp [Balanced,flat.1,flat.2,neg]
  · simp [curvature,flat.2,neg]
  · intro q phase; simp [cubicMoment,flat.2,neg,other,Int.mul_neg]; omega

private theorem single_tile {n : Nat} {row : Row} (full : Full n row) : Tile 1 n := by
  refine ⟨[row],rfl,?_,?_,?_⟩
  · simp [Balanced,full.1.1,full.1.2]
  · simp [curvature,full.1.2]
  · intro q phase; simp [cubicMoment,full.1.2,full.2]

private def plusFour : Row := [true,false,false,true]
private def minusFour : Row := [false,true,true,false]

private theorem block_four : Tile 4 4 := by
  refine ⟨[plusFour,minusFour,minusFour,plusFour],rfl,?_,by decide,?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide
  · intro q phase; simp [cubicMoment,plusFour,minusFour,third,moments,sign]; grind

private theorem triple_eight : Tile 3 8 := by
  let side : Row := [true,false,false,true,true,false,false,true]
  let center : Row := [false,true,false,true,true,false,true,false]
  refine ⟨[side,center,side],rfl,?_,by decide +kernel,?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide
  · intro q phase; simp [cubicMoment,side,center,third,moments,sign]; grind

def Admissible (q blocks : Nat) : Prop :=
  (blocks = 1 ∧ q%4=0) ∨ (2 ≤ blocks ∧ q%2=0) ∨ (blocks=2 ∧ 3 ≤ q) ∨ (4 ≤ blocks ∧ blocks%2=0)

theorem rectangle_spectrum {q blocks : Nat} (positive : 0 < q) (nonempty : 0 < blocks) :
    Rectangle q (4*blocks) ↔ Admissible q blocks := by
  constructor
  · intro rect
    by_cases one : blocks=1
    · subst blocks
      exact Or.inl ⟨rfl,four_necessity positive rect⟩
    by_cases even : q%2=0
    · exact Or.inr (Or.inl ⟨by omega,even⟩)
    have evenBlocks := odd_channels_obstruction (by omega) rect
    by_cases two : blocks=2
    · have other : q≠1 := by intro eq; subst q; subst blocks; exact eight_singleton rect
      exact Or.inr (Or.inr (Or.inl ⟨two,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,evenBlocks⟩))
  · rintro (⟨rfl,multiple⟩|⟨large,even⟩|⟨rfl,large⟩|⟨large,even⟩)
    · have count : (q/4)*4=q := by omega
      exact tile_realizes (count ▸ repeat_tile (q/4) block_four)
    · obtain ⟨offset,eq⟩ : ∃ offset, blocks=offset+2 := ⟨blocks-2,by omega⟩
      obtain ⟨row,flat⟩ := flat_rows offset
      have count : (q/2)*2=q := by omega
      exact tile_realizes (eq ▸ count ▸ repeat_tile (q/2) (pair_tile flat))
    · have flat : Flat 8 seedEight := by decide +kernel
      by_cases even : q%2=0
      · have count : (q/2)*2=q := by omega
        exact tile_realizes (count ▸ repeat_tile (q/2) (pair_tile flat))
      · have count : 3+(q/2-1)*2=q := by omega
        exact tile_realizes (count ▸ join_tiles triple_eight (repeat_tile (q/2-1) (pair_tile flat)))
    · obtain ⟨offset,eq⟩ : ∃ offset, 4*blocks=8*(offset+2) := ⟨blocks/2-2,by omega⟩
      obtain ⟨row,full⟩ := full_rows offset
      simpa [eq] using tile_realizes (repeat_tile q (single_tile full))

theorem length_spectrum {q ticks : Nat} (positive : 0 < q) (nonempty : 0 < ticks) :
    Feasible q ticks ↔ ∃ blocks, ticks = q*(4*blocks) ∧ Admissible q blocks := by
  rw [rectangular_reduction positive]
  constructor
  · rintro ⟨blocks,eq,rect⟩
    have pos : 0 < blocks := by
      cases blocks with | zero => simp at eq; omega | succ n => omega
    exact ⟨blocks,eq,(rectangle_spectrum positive pos).mp rect⟩
  · rintro ⟨blocks,eq,good⟩
    have pos : 0 < blocks := by unfold Admissible at good; omega
    exact ⟨blocks,eq,(rectangle_spectrum positive pos).mpr good⟩

def minimumRounds (q : Nat) : Nat := if q%4=0 then 4 else if q=1 then 16 else 8

theorem shortest_length {q : Nat} (positive : 0 < q) :
    Feasible q (q*minimumRounds q) ∧ ∀ ticks, 0<ticks → Feasible q ticks → q*minimumRounds q ≤ ticks := by
  have size : 0 < minimumRounds q := by unfold minimumRounds; split <;> (try split) <;> omega
  constructor
  · apply (length_spectrum positive (Nat.mul_pos positive size)).mpr
    unfold minimumRounds
    split
    · exact ⟨1,rfl,Or.inl ⟨rfl,by assumption⟩⟩
    · split
      · exact ⟨4,rfl,Or.inr (Or.inr (Or.inr ⟨by decide,by decide⟩))⟩
      · refine ⟨2,rfl,?_⟩
        unfold Admissible
        omega
  · intro ticks nonempty feasible
    obtain ⟨blocks,rfl,good⟩ := (length_spectrum positive nonempty).mp feasible
    apply Nat.mul_le_mul_left
    unfold minimumRounds Admissible at *
    split <;> (try split) <;> omega

def fourRow (polarity : Bool) : Row := [polarity,!polarity,!polarity,polarity]

private theorem four_shape (row : Row) (size : row.length = 4) (bal : Balanced row) :
    row = fourRow (row.headD false) := by
  have check : (words 4).all (fun item => decide (Balanced item → item = fourRow (item.headD false))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp check row ((mem_words row 4).mpr size))) bal

private theorem replicate_moments (n : Nat) (bit : Bool) :
    (moments (List.replicate n bit)).mass = sign bit * (n:Int) ∧
    2*(moments (List.replicate n bit)).first = sign bit * (n:Int) * ((n:Int)-1) := by
  induction n with
  | zero => simp [moments]
  | succ n ih => simp only [List.replicate_succ,moments,Int.natCast_succ]; grind

private theorem zero_switches (first : Bool) (tail : Row) (zero : pulses (first::tail)=0) :
    first :: tail = List.replicate (tail.length+1) first := by
  induction tail generalizing first with
  | nil => rfl
  | cons next rest ih =>
    rw [pulses] at zero
    by_cases eq : first=next
    · subst next
      simp at zero
      exact congrArg (fun word => first::word) (ih first zero)
    · simp [eq] at zero

private theorem one_switch (first : Bool) (tail : Row) (small : pulses (first::tail) ≤ 1) :
    ∃ front back : Nat, first::tail = List.replicate (front+1) first ++ List.replicate back (!first) := by
  induction tail generalizing first with
  | nil => exact ⟨0,0,rfl⟩
  | cons next rest ih =>
    rw [pulses] at small
    by_cases eq : first=next
    · subst next
      simp at small
      obtain ⟨front,back,shape⟩ := ih first small
      exact ⟨front+1,back,congrArg (fun word => first::word) shape⟩
    · have zero : pulses (next::rest)=0 := by simp [eq] at small; omega
      have other : next=(!first) := by cases first <;> cases next <;> simp_all
      refine ⟨0,rest.length+1,?_⟩
      exact congrArg (fun word => first::word) ((zero_switches next rest zero).trans (congrArg (List.replicate _) other))

private theorem balanced_switches (first : Bool) (tail : Row) (bal : Balanced (first::tail)) :
    2 ≤ pulses (first::tail) := by
  apply Classical.byContradiction
  intro notTwo
  obtain ⟨front,back,shape⟩ := one_switch first tail (by omega)
  obtain ⟨mass,linear⟩ := bal
  rw [shape, moments_append] at mass linear
  obtain ⟨frontMass,frontMoment⟩ := replicate_moments (front+1) first
  obtain ⟨backMass,backMoment⟩ := replicate_moments back (!first)
  have relation := mass
  rw [frontMass,backMass] at relation
  have same : back=front+1 := by cases first <;> simp [sign] at relation <;> omega
  subst back
  have cancel : (moments (List.replicate (front+1) first)).first +
      (moments (List.replicate (front+1) (!first))).first=0 := by
    cases first <;> simp [sign,Int.neg_mul] at frontMoment backMoment ⊢ <;> omega
  simp only [cancel,Int.zero_add,List.length_replicate,Int.mul_eq_zero] at linear
  rcases linear with zero | zero
  · omega
  · rw [zero] at backMass
    cases first <;> simp [sign] at backMass <;> omega

private def lastSign (first : Bool) : Row → Bool
  | [] => first
  | next :: rest => lastSign next rest

private theorem switches_join (first : Bool) (tail : Row) (next : Bool) (rest : Row) :
    pulses (first::(tail ++ (next::rest))) = pulses (first::tail) +
      (if lastSign first tail = next then 0 else 1) + pulses (next::rest) := by
  induction tail generalizing first with
  | nil => simp [pulses,lastSign]
  | cons bit tail ih =>
    change (if first=bit then 0 else 1) + pulses (bit::(tail ++ (next::rest))) = _
    rw [ih]
    change _ = ((if first=bit then 0 else 1)+pulses (bit::tail)) + _ + _
    simp only [lastSign]; omega

private theorem switch_parity (first : Bool) (tail : Row) :
    pulses (first::tail)%2 = (if lastSign first tail = first then 0 else 1) := by
  induction tail generalizing first with
  | nil => simp [lastSign,pulses]
  | cons next tail ih =>
    have prev := ih next
    simp only [lastSign,pulses]
    have step (a b c : Bool) (n : Nat) (eq : n%2 = if c=b then 0 else 1) :
        ((if a=b then 0 else 1)+n)%2 = (if c=a then 0 else 1) := by
      cases a <;> cases b <;> cases c <;> simp at eq ⊢ <;> omega
    exact step first next (lastSign next tail) _ prev

private theorem flip_switches (first : Bool) (tail : Row) :
    pulses ((!first)::tail.map Bool.not) = pulses (first::tail) ∧
      lastSign (!first) (tail.map Bool.not) = !(lastSign first tail) := by
  induction tail generalizing first with
  | nil => simp [pulses,lastSign]
  | cons next tail ih =>
    obtain ⟨count,endBit⟩ := ih next
    simp only [List.map_cons,pulses,lastSign,count,endBit]
    cases first <;> cases next <;> simp

private theorem four_sequence (first : Bool) (rest : Row) :
    clockSequence (fourRow first) (rest.map fourRow) =
      (first::rest) ++ ((!first)::rest.map Bool.not) ++ ((!first)::rest.map Bool.not) ++ (first::rest) := by
  simp [fourRow, clockSequence, List.map_map, List.filterMap_map, Function.comp_def, List.append_assoc]

theorem four_round_switch_formula (first : Bool) (rest : Row) :
    pulses (clockSequence (fourRow first) (rest.map fourRow)) =
      4*pulses (first::rest) + (if pulses (first::rest)%2=0 then 2 else 1) := by
  rw [four_sequence]
  simp only [List.append_assoc]
  let inv := rest.map Bool.not
  change pulses (first::(rest ++ ((!first)::(inv ++ ((!first)::(inv ++ (first::rest))))))) = _
  rw [switches_join, switches_join (!first) inv, switches_join (!first) inv]
  obtain ⟨flip,endBit⟩ := flip_switches first rest
  have parity := switch_parity first rest
  dsimp only [inv]
  rw [flip,endBit]
  generalize h : lastSign first rest = final at parity ⊢
  cases first <;> cases final <;> simp at parity <;> simp [parity] <;> omega

theorem four_round_lower_bound (q : Nat) (positive : 0 < q) (first : Row) (rest : List Row)
    (sizes : ∀ row ∈ first::rest, row.length = 4 ∧ Balanced row) (refocus : Refocuses q (first::rest)) :
    10 ≤ pulses (clockSequence first rest) := by
  have bal := (four_rounds_iff_balanced q positive (first::rest) sizes).mp refocus
  obtain ⟨start,others⟩ := List.forall_mem_cons.mp sizes
  let signs := rest.map (fun row => row.headD false)
  have small := balanced_switches (first.headD false) signs bal
  have head := four_shape first start.1 start.2
  have tail : rest = signs.map fourRow := by
    change rest = (rest.map _).map _
    rw [List.map_map]
    exact (List.map_id rest).symm.trans (List.map_congr_left fun row hm => four_shape row (others row hm).1 (others row hm).2)
  calc
    10 ≤ 4*pulses ((first.headD false)::signs) + (if pulses ((first.headD false)::signs)%2=0 then 2 else 1) := by
      split <;> omega
    _ = pulses (clockSequence (fourRow (first.headD false)) (signs.map fourRow)) := (four_round_switch_formula _ _).symm
    _ = pulses (clockSequence first rest) := by rw [← head, ← tail]

private theorem constant_run (bit : Bool) (more : Nat) :
    pulses (bit :: List.replicate more bit) = 0 ∧ lastSign bit (List.replicate more bit) = bit := by
  induction more with
  | zero => simp [pulses,lastSign]
  | succ more ih => simp [List.replicate_succ,pulses,lastSign,ih]

theorem four_round_attainment {q : Nat} (positive : 0 < q) (multiple : q%4=0) :
    ∃ first rest, (first::rest).length=q ∧ (∀ row ∈ first::rest, row.length=4 ∧ Balanced row) ∧
      Refocuses q (first::rest) ∧ pulses (clockSequence first rest)=10 := by
  let n := q/4
  let signs := List.replicate n true ++ List.replicate (2*n) false ++ List.replicate n true
  have nPos : 0<n := by dsimp [n]; omega
  have count : signs.length=q := by simp [signs,n]; omega
  have bal : Balanced signs := by
    obtain ⟨posMass,posFirst⟩ := replicate_moments n true
    obtain ⟨negMass,negFirst⟩ := replicate_moments (2*n) false
    simp [sign] at posMass posFirst negMass negFirst
    simp [Balanced,signs,moments_append,posMass,negMass]
    grind
  have two : pulses signs=2 := by
    obtain ⟨a,eq⟩ : ∃ a, n=a+1 := ⟨n-1,by omega⟩
    have twice : 2*n = (2*a+1)+1 := by omega
    dsimp only [signs]
    rw [twice,eq,List.append_assoc]
    change pulses (true::(List.replicate a true ++ (false::(List.replicate (2*a+1) false ++ (true::List.replicate a true)))))=2
    rw [switches_join,switches_join, (constant_run true a).1,(constant_run true a).2,
      (constant_run false (2*a+1)).1,(constant_run false (2*a+1)).2]
    decide
  have memberSpec (bit : Bool) : (fourRow bit).length=4 ∧ Balanced (fourRow bit) := by cases bit <;> decide
  have occurs : ∀ row ∈ signs.map fourRow, row.length=4 ∧ Balanced row := by
    intro row hm; obtain ⟨bit,_,rfl⟩ := List.mem_map.mp hm; exact memberSpec bit
  have orient : (signs.map fourRow).map (fun row => row.headD false) = signs := by simp [List.map_map,Function.comp_def,fourRow]
  have refocus := (four_rounds_iff_balanced q positive (signs.map fourRow) occurs).mpr (by rw [orient]; exact bal)
  cases eq : signs with
  | nil => rw [eq] at count; simp at count; omega
  | cons first rest =>
    rw [eq] at occurs refocus count two
    refine ⟨fourRow first,rest.map fourRow,by simpa using count,occurs,refocus,?_⟩
    rw [four_round_switch_formula,two]
    decide

private def rowWeight (row : Row) := (moments row).second / 8
private def rowDefect (row : Row) := (third row - 84*rowWeight row) / 48

private def eightCandidates := (words 8).filter fun row => decide (Balanced row)

private theorem eight_mem {row : Row} (good : EightRow row) : row ∈ eightCandidates := by
  simpa [eightCandidates,mem_words,EightRow] using good

private def rowData (row : Row) : Prop :=
  (moments row).second = 8*rowWeight row ∧ third row = 84*rowWeight row + 48*rowDefect row ∧
  (rowWeight row = 0 → rowDefect row ≠ 0) ∧ (rowWeight row ≠ 0 → rowDefect row = 0)

private instance (row : Row) : Decidable (rowData row) := by unfold rowData; infer_instance

private theorem row_data {row : Row} (good : EightRow row) : rowData row := by
  have checked : eightCandidates.all (fun candidate => decide (rowData candidate)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked _ (eight_mem good))

private def pairData (left right : Row) : Prop :=
  (left ≠ right → 4 ≤ mismatches left right) ∧ 1 ≤ mismatches right left.tail ∧
  (left ≠ right → rowWeight left = 0 → rowWeight right = 0 → 10 ≤ mismatches left right + mismatches right left.tail)

private instance (left right : Row) : Decidable (pairData left right) := by unfold pairData; infer_instance

private theorem pair_data {left right : Row} (first : EightRow left) (last : EightRow right) : pairData left right := by
  have checked : eightCandidates.all (fun a => eightCandidates.all (fun b => decide (pairData a b))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked _ (eight_mem first)) _ (eight_mem last))

private def lowPattern (left middle right dLeft dMiddle dRight : Int) : Prop :=
  (0 ≤ left ∧ right ≤ 0 ∧ (0 < left ∨ right < 0) ∧ dLeft ≤ 0 ∧ dMiddle ≤ 0 ∧ dRight ≤ 0) ∨
  (left = 2 ∧ middle = 0 ∧ right = -2 ∧ dLeft = 0 ∧ dMiddle = 1 ∧ dRight = 0)

private instance (left middle right dLeft dMiddle dRight : Int) : Decidable (lowPattern left middle right dLeft dMiddle dRight) := by
  unfold lowPattern; infer_instance

private def tripleData (a b c : Row) : Prop := a ≠ b → b ≠ c →
  mismatches a b + mismatches b c + mismatches c a.tail ≤ 9 →
  lowPattern (rowWeight a) (rowWeight b) (rowWeight c) (rowDefect a) (rowDefect b) (rowDefect c) ∨
  lowPattern (-rowWeight a) (-rowWeight b) (-rowWeight c) (-rowDefect a) (-rowDefect b) (-rowDefect c)

private instance (a b c : Row) : Decidable (tripleData a b c) := by unfold tripleData; infer_instance

private theorem triple_data {a b c : Row} (ga : EightRow a) (gb : EightRow b) (gc : EightRow c) : tripleData a b c := by
  have checked : eightCandidates.all (fun left => eightCandidates.all (fun middle =>
      eightCandidates.all (fun right => decide (tripleData left middle right)))) = true := by
    set_option maxRecDepth 16384 in decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ (eight_mem ga)) _ (eight_mem gb)) _ (eight_mem gc))

private def rowEdges (first : Row) : List Row → Nat
  | [] => 0
  | next :: rest => mismatches first next + rowEdges next rest

private def endRow (first : Row) : List Row → Row
  | [] => first
  | next :: rest => endRow next rest

private theorem edges_formula (first : Row) (rest : List Row) :
    clockPulses first rest = rowEdges first rest + mismatches (endRow first rest) first.tail := by
  unfold clockPulses
  congr 1
  · induction rest generalizing first with
    | nil => rfl
    | cons next tail ih => exact congrArg (mismatches first next + ·) (ih next)
  · congr 1
    induction rest generalizing first with
    | nil => rfl
    | cons next tail ih => exact ih next

private theorem self_distance (row : Row) : mismatches row row = 0 := by
  induction row with | nil => rfl | cons bit tail ih => simp [mismatches,ih]

private theorem edges_repeat (first : Row) (count : Nat) (rest : List Row) :
    rowEdges first (List.replicate count first ++ rest) = rowEdges first rest ∧
    endRow first (List.replicate count first ++ rest) = endRow first rest := by
  induction count with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ,rowEdges,endRow,self_distance] using ih

private theorem first_run (first : Row) (rest : List Row) :
    (∃ n, rest = List.replicate n first) ∨
    ∃ n next tail, rest = List.replicate n first ++ next::tail ∧ first ≠ next := by
  induction rest with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons next tail ih =>
    by_cases same : first = next
    · subst next
      rcases ih with ⟨n,rfl⟩ | ⟨n,other,remaining,rfl,different⟩
      · exact Or.inl ⟨n+1,by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨n+1,other,remaining,by simp [List.replicate_succ],different⟩
    · exact Or.inr ⟨0,next,tail,rfl,same⟩

private theorem curve_block (row : Row) (n : Nat) (rest : List Row) :
    curvature (List.replicate n row ++ rest) = (n:Int)*(moments row).second + curvature rest := by
  induction n with
  | zero => simp
  | succ n ih =>
    change curvature (row :: (List.replicate n row ++ rest)) = _
    have step (rows : List Row) : curvature (row::rows) = (moments row).second + curvature rows := by simp [curvature]
    rw [step,ih]; grind

private theorem cube_block (row : Row) (n : Nat) (q phase : Int) (rest : List Row) :
    2*cubicMoment q phase (List.replicate n row ++ rest) =
      (n:Int)*(2*q*third row + 3*(2*phase+n-1)*(moments row).second) + 2*cubicMoment q (phase+n) rest := by
  induction n generalizing phase with
  | zero => simp
  | succ n ih =>
    change 2*(q*third row + 3*phase*(moments row).second + cubicMoment q (phase+1) (List.replicate n row ++ rest)) = _
    have shift : phase+1+(n:Int) = phase+((n+1:Nat):Int) := by omega
    have recur := ih (phase+1)
    rw [shift] at recur
    grind

private theorem block_equations (q x y z : Nat) (a b c : Row)
    (ga : EightRow a) (gb : EightRow b) (gc : EightRow c)
    (mass : curvature (List.replicate x a ++ (List.replicate y b ++ List.replicate z c)) = 0)
    (cubic : cubicMoment q 0 (List.replicate x a ++ (List.replicate y b ++ List.replicate z c)) = 0) :
    (x:Int)*rowWeight a + (y:Int)*rowWeight b + (z:Int)*rowWeight c = 0 ∧
    -(x:Int)*(x+y)*rowWeight a + (z:Int)*(y+z)*rowWeight c +
      4*(q:Int)*((x:Int)*rowDefect a+(y:Int)*rowDefect b+(z:Int)*rowDefect c) = 0 := by
  obtain ⟨squareA,cubeA,_⟩ := row_data ga
  obtain ⟨squareB,cubeB,_⟩ := row_data gb
  obtain ⟨squareC,cubeC,_⟩ := row_data gc
  have lastMass := curve_block c z []
  simp only [List.append_nil] at lastMass
  rw [curve_block,curve_block,lastMass,squareA,squareB,squareC] at mass
  have count : (x:Int)*rowWeight a + (y:Int)*rowWeight b + (z:Int)*rowWeight c = 0 := by
    simp [curvature] at mass; grind
  refine ⟨count,?_⟩
  have raw : 2*cubicMoment q 0 (List.replicate x a ++ (List.replicate y b ++ List.replicate z c)) = 0 := by rw [cubic]; decide
  have lastCube := cube_block c z q (0+(x:Int)+(y:Int)) []
  simp only [List.append_nil] at lastCube
  rw [cube_block,cube_block,lastCube,squareA,squareB,squareC,cubeA,cubeB,cubeC] at raw
  simp only [cubicMoment] at raw
  have center := congrArg (fun t : Int => (168*(q:Int)+24*(2*(x:Int)+(y:Int)-1))*t) count
  grind

private theorem no_golden (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (x:Int)*x ≠ (x:Int)*y+(y:Int)*y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x smaller =>
    intro eq
    have large : y < x := by
      apply Classical.byContradiction
      intro contrary
      have bound := Int.mul_le_mul_of_nonneg_left (show (x:Int) ≤ y by omega) (show 0 ≤ (x:Int) by omega)
      have pos := Int.mul_pos (show 0 < (y:Int) by omega) (show 0 < (y:Int) by omega)
      omega
    apply smaller y large (x-y) hy (by omega)
    have split : ((x-y:Nat):Int) = (x:Int)-y := by omega
    rw [split]
    grind

private theorem no_pattern (q x y z : Nat) (left middle right dLeft dMiddle dRight : Int)
    (size : q=x+y+z) (xpos : 0<x) (ypos : 0<y) (zpos : 0<z)
    (mass : (x:Int)*left+(y:Int)*middle+(z:Int)*right=0)
    (cubic : -(x:Int)*(x+y)*left+(z:Int)*(y+z)*right+4*(q:Int)*((x:Int)*dLeft+(y:Int)*dMiddle+(z:Int)*dRight)=0)
    (pattern : lowPattern left middle right dLeft dMiddle dRight) : False := by
  have xPos : 0 < (x:Int) := by omega
  have yPos : 0 < (y:Int) := by omega
  have zPos : 0 < (z:Int) := by omega
  have xyPos : 0 < (x:Int)*((x:Int)+y) := Int.mul_pos xPos (by omega)
  have yzPos : 0 < (z:Int)*((y:Int)+z) := Int.mul_pos zPos (by omega)
  rcases pattern with ⟨la,rc,strict,da,db,dc⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have one := Int.mul_nonneg (Int.le_of_lt xyPos) la
    have two := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt yzPos) rc
    have sumDef : (x:Int)*dLeft+(y:Int)*dMiddle+(z:Int)*dRight ≤ 0 := by
      have termA := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt xPos) da
      have termB := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt yPos) db
      have termC := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt zPos) dc
      omega
    have totalDef := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(q:Int) by omega) sumDef
    rw [Int.neg_mul,Int.neg_mul] at cubic
    rcases strict with positive | negative
    · have strictOne := Int.mul_pos xyPos positive
      omega
    · have strictTwo := Int.mul_neg_of_pos_of_neg yzPos negative
      omega
  · have equal : x=z := by omega
    subst z; subst q
    exact no_golden x y xpos ypos (by grind)

private theorem one_block_impossible (q x : Nat) (a : Row) (good : EightRow a) (qpos : 0<q) (xpos : 0<x)
    (mass : curvature (List.replicate x a)=0) (cubic : cubicMoment q 0 (List.replicate x a)=0) : False := by
  obtain ⟨eq,raw⟩ := block_equations q x 0 0 a a a good good good (by simpa using mass) (by simpa using cubic)
  simp only [Int.natCast_zero,Int.zero_mul,Int.mul_zero,Int.add_zero] at eq raw
  have nonzero : (x:Int)≠0 := by omega
  have weight : rowWeight a=0 := (Int.mul_eq_zero.mp eq).resolve_left nonzero
  rw [weight] at raw
  have qne : 4*(q:Int)≠0 := by omega
  have : rowDefect a=0 := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp (by simpa using raw : 4*(q:Int)*((x:Int)*rowDefect a)=0)).resolve_left qne)).resolve_left nonzero
  exact (row_data good).2.2.1 weight this

private theorem two_blocks_impossible (q x z : Nat) (a c : Row) (ga : EightRow a) (gc : EightRow c)
    (xpos : 0<x) (zpos : 0<z) (different : a≠c) (cheap : mismatches a c+mismatches c a.tail≤9)
    (mass : curvature (List.replicate x a ++ List.replicate z c)=0)
    (cubic : cubicMoment q 0 (List.replicate x a ++ List.replicate z c)=0) : False := by
  obtain ⟨eq,raw⟩ := block_equations q x 0 z a a c ga ga gc (by simpa using mass) (by simpa using cubic)
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero,Int.zero_add] at eq raw
  have xne : (x:Int)≠0 := by omega
  have zne : (z:Int)≠0 := by omega
  have nonzero : rowWeight a≠0 := by
    intro zero
    rw [zero] at eq
    have last := (Int.mul_eq_zero.mp (by simpa using eq : (z:Int)*rowWeight c=0)).resolve_left zne
    have := (pair_data ga gc).2.2 different zero last
    omega
  have last : rowWeight c≠0 := by
    intro zero
    rw [zero] at eq
    exact nonzero ((Int.mul_eq_zero.mp (by simpa using eq : (x:Int)*rowWeight a=0)).resolve_left xne)
  rw [(row_data ga).2.2.2 nonzero,(row_data gc).2.2.2 last] at raw
  have scaled := congrArg (fun t : Int => (z:Int)*t) eq
  have both : (x:Int)*((x:Int)+z)*rowWeight a=0 := by grind
  have positive := Int.mul_pos (show 0<(x:Int) by omega) (show 0<(x:Int)+z by omega)
  exact nonzero ((Int.mul_eq_zero.mp both).resolve_left (by omega))

private theorem three_blocks_impossible (q x y z : Nat) (a b c : Row) (ga : EightRow a) (gb : EightRow b) (gc : EightRow c)
    (size : q=x+y+z) (xpos : 0<x) (ypos : 0<y) (zpos : 0<z) (ab : a≠b) (bc : b≠c)
    (cheap : mismatches a b+mismatches b c+mismatches c a.tail ≤ 9)
    (mass : curvature (List.replicate x a ++ (List.replicate y b ++ List.replicate z c))=0)
    (cubic : cubicMoment q 0 (List.replicate x a ++ (List.replicate y b ++ List.replicate z c))=0) : False := by
  obtain ⟨eq,raw⟩ := block_equations q x y z a b c ga gb gc mass cubic
  rcases triple_data ga gb gc ab bc cheap with pattern | pattern
  · exact no_pattern q x y z _ _ _ _ _ _ size xpos ypos zpos eq raw pattern
  · apply no_pattern q x y z _ _ _ _ _ _ size xpos ypos zpos _ _ pattern <;> grind

private theorem low_walk_impossible (q : Nat) (a : Row) (rest : List Row)
    (size : (a::rest).length=q) (good : ∀ row ∈ a::rest, EightRow row)
    (mass : curvature (a::rest)=0) (cubic : cubicMoment q 0 (a::rest)=0)
    (cheap : rowEdges a rest + mismatches (endRow a rest) a.tail ≤ 9) : False := by
  have ga := good a (by simp)
  have qpos : 0<q := by simp [← size]
  rcases first_run a rest with ⟨n,rfl⟩ | ⟨n,b,tail,rfl,ab⟩
  · exact one_block_impossible q (n+1) a ga qpos (by omega) mass cubic
  · rw [(edges_repeat a n _).1,(edges_repeat a n _).2] at cheap
    simp only [rowEdges,endRow] at cheap
    have gb : EightRow b := good b (by simp)
    have dab := (pair_data ga gb).1 ab
    rcases first_run b tail with ⟨m,rfl⟩ | ⟨m,c,tail,rfl,bc⟩
    · have dist := edges_repeat b m []
      simp only [List.append_nil,rowEdges,endRow] at dist
      rw [dist.1,dist.2] at cheap
      exact two_blocks_impossible q (n+1) (m+1) a b ga gb (by omega) (by omega) ab (by omega) mass cubic
    · rw [(edges_repeat b m _).1,(edges_repeat b m _).2] at cheap
      simp only [rowEdges,endRow] at cheap
      have gc : EightRow c := good c (by simp)
      have dbc := (pair_data gb gc).1 bc
      rcases first_run c tail with ⟨k,rfl⟩ | ⟨k,d,tail,rfl,cd⟩
      · have dist := edges_repeat c k []
        simp only [List.append_nil,rowEdges,endRow] at dist
        rw [dist.1,dist.2] at cheap
        apply three_blocks_impossible q (n+1) (m+1) (k+1) a b c ga gb gc _ (by omega) (by omega) (by omega) ab bc (by omega) mass cubic
        simp at size; omega
      · rw [(edges_repeat c k _).1,(edges_repeat c k _).2] at cheap
        simp only [rowEdges,endRow] at cheap
        have gd : EightRow d := good d (by simp)
        have dcd := (pair_data gc gd).1 cd
        omega

theorem eight_round_lower_bound (q : Nat) (positive : 0<q) (first : Row) (rest : List Row)
    (size : (first::rest).length=q) (good : ∀ row ∈ first::rest, EightRow row)
    (refocus : Refocuses q (first::rest)) : 10 ≤ pulses (clockSequence first rest) := by
  obtain ⟨_,mass,cubic⟩ := (refocuses_iff_moments positive _).mp refocus
  have sizes (row : Row) (hm : row ∈ rest) : row.length=first.length := by
    exact (good row (by simp [hm])).1.trans (good first (by simp)).1.symm
  rw [clock_sequence_pulses first rest sizes,edges_formula]
  apply Classical.byContradiction
  intro contrary
  exact low_walk_impossible q first rest size good mass cubic (by omega)

theorem eight_round_attainment {q : Nat} (positive : 0<q) (even : q%2=0) :
    ∃ first rest, (first::rest).length=q ∧ (∀ row ∈ first::rest, EightRow row) ∧
      Refocuses q (first::rest) ∧ pulses (clockSequence first rest)=10 := by
  let a := seedEight
  let b := a.map Bool.not
  have ga : EightRow a := by unfold EightRow Balanced; decide
  have gb : EightRow b := by unfold EightRow Balanced; decide
  have asq : (moments a).second=0 := by decide
  have bsq : (moments b).second=0 := by decide
  have ath : third a= -48 := by decide +kernel
  have bth : third b=48 := by decide +kernel
  let n := q/2-1
  have count : q=(n+1)+(n+1) := by dsimp [n]; omega
  let rest := List.replicate n a ++ b :: List.replicate n b
  have blocks : a::rest = List.replicate (n+1) a ++ (List.replicate (n+1) b ++ []) := by simp [rest,List.replicate_succ]
  have members : ∀ row ∈ a::rest, EightRow row := by
    intro row occurs
    suffices row=a ∨ row=b from this.elim (fun h => h ▸ ga) (fun h => h ▸ gb)
    simp [rest] at occurs; grind
  refine ⟨a,rest,by simp [rest]; omega,members,?_,?_⟩
  · apply (refocuses_iff_moments positive _).mpr
    refine ⟨fun row hm => (members row hm).2,?_,?_⟩
    · rw [blocks,curve_block,curve_block,asq,bsq]; simp [curvature]
    · have total := cube_block a (n+1) q 0 (List.replicate (n+1) b ++ [])
      rw [cube_block b,asq,bsq,ath,bth] at total
      rw [blocks]
      simp only [cubicMoment] at total
      grind
  · rw [clock_sequence_pulses a rest (fun row hm => (members row (by simp [hm])).1.trans ga.1.symm),edges_formula]
    dsimp only [rest]
    rw [(edges_repeat a n _).1,(edges_repeat a n _).2]
    simp only [rowEdges,endRow]
    have dist := edges_repeat b n []
    simp only [List.append_nil,rowEdges,endRow] at dist
    rw [dist.1,dist.2]; decide

def AtRounds (q n : Nat) (first : Row) (rest : List Row) : Prop :=
  (first::rest).length=q ∧ (∀ row ∈ first::rest, row.length=n) ∧ Refocuses q (first::rest)

theorem even_shortest_switches {q : Nat} (positive : 0<q) (even : q%2=0) :
    (∃ first rest, AtRounds q (minimumRounds q) first rest ∧ pulses (clockSequence first rest)=10) ∧
    ∀ first rest, AtRounds q (minimumRounds q) first rest → 10 ≤ pulses (clockSequence first rest) := by
  by_cases four : q%4=0
  · have rounds : minimumRounds q=4 := by simp [minimumRounds,four]
    rw [rounds]
    obtain ⟨first,rest,size,good,refocus,count⟩ := four_round_attainment positive four
    refine ⟨⟨first,rest,⟨size,fun row hm => (good row hm).1,refocus⟩,count⟩,?_⟩
    rintro head tail ⟨_,lengths,physical⟩
    have bal := ((refocuses_iff_moments positive _).mp physical).1
    exact four_round_lower_bound q positive head tail (fun row hm => ⟨lengths row hm,bal row hm⟩) physical
  · have rounds : minimumRounds q=8 := by simp [minimumRounds,four,show q≠1 by omega]
    rw [rounds]
    obtain ⟨first,rest,size,good,refocus,count⟩ := eight_round_attainment positive even
    refine ⟨⟨first,rest,⟨size,fun row hm => (good row hm).1,refocus⟩,count⟩,?_⟩
    rintro head tail ⟨length,lengths,physical⟩
    have bal := ((refocuses_iff_moments positive _).mp physical).1
    exact eight_round_lower_bound q positive head tail length (fun row hm => ⟨lengths row hm,bal row hm⟩) physical

def singlePhaseWord : Row := seedEight ++ seedEight.map Bool.not

private def halfTable (offset : Int) := (words 8).map (fun row => (rowCube offset 1 row,row))

private theorem half_mem (row : Row) (size : row.length=8) (offset : Int) :
    (rowCube offset 1 row,row) ∈ halfTable offset := List.mem_map.mpr ⟨row,(mem_words _ _).mpr size,rfl⟩

private theorem shifted_cube_unique (row : Row) (size : row.length=16) (zero : rowCube 4 1 row=0) :
    row=singlePhaseWord ∨ row=singlePhaseWord.map Bool.not := by
  have checked : (halfTable 4).all (fun left => (halfTable 12).all (fun right =>
      decide (left.1+right.1≠0) || decide (left.2++right.2=singlePhaseWord ∨ left.2++right.2=singlePhaseWord.map Bool.not))) = true := by
    set_option maxHeartbeats 4000000 in set_option maxRecDepth 16384 in decide +kernel
  let left := row.take 8
  let right := row.drop 8
  have ls : left.length=8 := by simp [left,size]
  have rs : right.length=8 := by simp [right,size]
  have split : left++right=row := List.take_append_drop 8 row
  have sum := cube_append left right 4
  rw [split,ls,zero] at sum
  have tested := List.all_eq_true.mp (List.all_eq_true.mp checked _ (half_mem left ls 4)) _ (half_mem right rs 12)
  have halfZero : rowCube 4 1 left+rowCube 12 1 right=0 := sum.symm
  change (decide (rowCube 4 1 left+rowCube 12 1 right≠0) || decide (left++right=singlePhaseWord ∨ left++right=singlePhaseWord.map Bool.not))=true at tested
  simpa [halfZero,split] using tested

theorem single_phase_shortest_classification (row : Row) (size : row.length=16) :
    Refocuses 1 [row] ↔ row=singlePhaseWord ∨ row=singlePhaseWord.map Bool.not := by
  rw [refocuses_iff_moments (by decide : 0<1)]
  constructor
  · rintro ⟨bal,square,cube⟩
    obtain ⟨zeroth,first⟩ := bal row (by simp)
    simp [curvature] at square
    simp [cubicMoment] at cube
    exact shifted_cube_unique row size (by simp [row_cube_moments,zeroth,first,square,cube])
  · rintro (rfl|rfl) <;> simp <;> unfold Balanced <;> decide +kernel

theorem single_phase_shortest_switches (row : Row) (size : row.length=16) (physical : Refocuses 1 [row]) :
    pulses (clockSequence row [])=10 := by
  rcases (single_phase_shortest_classification row size).mp physical with rfl|rfl <;> decide +kernel

private def threeSide : Row := [true,false,false,true,true,false,false,true]
private def threeCenter : Row := [false,true,false,true,true,false,true,false]
private def threeOtherSide : Row := [true,false,true,false,false,true,false,true]
private def threeOtherCenter : Row := [false,false,true,true,true,true,false,false]

def threePhaseSolutions : List (List Row × Nat) :=
  let best := [threeSide,threeCenter,threeSide]
  let other := [threeOtherSide,threeOtherCenter,threeOtherSide]
  [(best,12),(best.map (List.map Bool.not),12),(other,14),(other.map (List.map Bool.not),14)]

private def threeCase (a b c : Row) : Prop :=
  (curvature [a,b,c]=0 ∧ cubicMoment 3 0 [a,b,c]=0) ↔ ([a,b,c],pulses (clockSequence a [b,c])) ∈ threePhaseSolutions

private instance (a b c : Row) : Decidable (threeCase a b c) := by unfold threeCase; infer_instance

theorem three_phase_shortest_classification (a b c : Row) (ga : EightRow a) (gb : EightRow b) (gc : EightRow c) :
    Refocuses 3 [a,b,c] ↔ ([a,b,c],pulses (clockSequence a [b,c])) ∈ threePhaseSolutions := by
  have checked : eightCandidates.all (fun left => eightCandidates.all (fun middle =>
      eightCandidates.all (fun right => decide (threeCase left middle right))))=true := by
    set_option maxRecDepth 16384 in decide +kernel
  have result := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ (eight_mem ga)) _ (eight_mem gb)) _ (eight_mem gc))
  have allBalanced : ∀ row ∈ [a,b,c], Balanced row := by simpa using And.intro ga.2 (And.intro gb.2 gc.2)
  simpa [refocuses_iff_moments (by decide : 0<3),allBalanced,threeCase] using result

theorem three_phase_shortest_switches :
    (∀ a b c, EightRow a → EightRow b → EightRow c → Refocuses 3 [a,b,c] → 12 ≤ pulses (clockSequence a [b,c])) ∧
    ∃ a b c, EightRow a ∧ EightRow b ∧ EightRow c ∧ Refocuses 3 [a,b,c] ∧ pulses (clockSequence a [b,c])=12 := by
  constructor
  · intro a b c ga gb gc physical
    have mem := (three_phase_shortest_classification a b c ga gb gc).mp physical
    simp only [threePhaseSolutions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    omega
  · have side : EightRow threeSide := by unfold EightRow Balanced; decide
    have center : EightRow threeCenter := by unfold EightRow Balanced; decide
    exact ⟨threeSide,threeCenter,threeSide,side,center,side,
      (three_phase_shortest_classification _ _ _ side center side).mpr (by decide +kernel),by decide +kernel⟩

end Frontiers.CubicClock

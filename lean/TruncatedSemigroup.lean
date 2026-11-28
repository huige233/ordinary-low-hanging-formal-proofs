import Lean

namespace TruncatedSemigroup

structure Family where
  last : Int
  stride : Int
  tail : Int
  dilation : Int
  rows_min : 2 ≤ last
  rows_fit : last < stride
  tail_pos : 0 < tail
  tail_fit : tail ≤ stride
  dilation_pos : 0 < dilation
  bezout : ∃ left right : Int, left * (last * stride + tail) + right * dilation = 1

def base (s : Family) : Int := s.last * s.stride + s.tail

def aperyThreshold (s : Family) : Int := min (s.stride-s.tail) (max 0 (s.stride-s.last-2))

def frontierThreshold (s : Family) : Int := min (s.stride-s.tail) (s.stride-s.last-1)

theorem thresholds_ordered (s : Family) : aperyThreshold s ≤ frontierThreshold s := by
  have := s.rows_fit
  unfold aperyThreshold frontierThreshold
  omega

def value (s : Family) (level row col : Int) : Int :=
  level * base s + s.dilation * (row * s.stride + col)

def Valid (s : Family) (row col : Int) : Prop :=
  0 ≤ row ∧ 0 ≤ col ∧ col < s.stride ∧ (row < s.last ∨ row = s.last ∧ col < s.tail)

def Member (s : Family) (number : Int) : Prop :=
  ∃ plain unit jump both : Int, 0 ≤ plain ∧ 0 ≤ unit ∧ 0 ≤ jump ∧ 0 ≤ both ∧
    number = plain * base s + unit * (base s + s.dilation) +
      jump * (base s + s.dilation * s.stride) + both * (base s + s.dilation * (s.stride + 1))

def PseudoFrobenius (s : Family) (number : Int) : Prop :=
  ¬Member s number ∧ ∀ increment : Int, 0 < increment → Member s increment → Member s (number + increment)

private theorem base_pos (s : Family) : 0 < base s := by
  have := s.rows_min
  have := s.rows_fit
  have := s.tail_pos
  have := Int.mul_pos (a := s.last) (b := s.stride) (by omega) (by omega)
  unfold base
  omega

private theorem dilation_pos (s : Family) : 0 < s.dilation := s.dilation_pos

local macro "products" : tactic => `(tactic|
  (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_zero, Int.zero_mul, Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm,
    Int.mul_assoc] <;> omega))

theorem rectangle (s : Family) (number : Int) : Member s number ↔
    ∃ level row col : Int, 0 ≤ row ∧ row ≤ level ∧ 0 ≤ col ∧ col ≤ level ∧
      number = value s level row col := by
  constructor
  · rintro ⟨plain, unit, jump, both, hp, hu, hj, hb, rfl⟩
    refine ⟨plain + unit + jump + both, jump + both, unit + both, by omega, by omega,
      by omega, by omega, ?_⟩
    unfold value
    products
  · rintro ⟨level, row, col, hr, hrq, hc, hcq, rfl⟩
    let shared := min row col
    refine ⟨level - row - col + shared, col - shared, row - shared, shared,
      by dsimp [shared]; omega, by dsimp [shared]; omega, by dsimp [shared]; omega,
      by dsimp [shared]; omega, ?_⟩
    unfold value
    products

private theorem rectangle_intro (s : Family) {level row col : Int}
    (hr : 0 ≤ row) (hrq : row ≤ level) (hc : 0 ≤ col) (hcq : col ≤ level) :
    Member s (value s level row col) := (rectangle s _).mpr ⟨_, _, _, hr, hrq, hc, hcq, rfl⟩

private theorem residue_bounds {s : Family} {row col : Int} (good : Valid s row col) :
    0 ≤ row * s.stride + col ∧ row * s.stride + col < base s := by
  obtain ⟨hr, hc, hh, bound⟩ := good
  have := s.rows_fit
  have := s.rows_min
  have := s.tail_pos
  have nonneg := Int.mul_nonneg hr (show 0 ≤ s.stride by omega)
  unfold base
  rcases bound with interior | ⟨rfl, edge⟩
  · have scale := Int.mul_le_mul_of_nonneg_right (show row + 1 ≤ s.last by omega)
      (show 0 ≤ s.stride by omega)
    rw [Int.add_mul, Int.one_mul] at scale
    omega
  · omega

private theorem wraps {s : Family} {q k r t : Int} (rmax : r < base s)
    (tmin : 0 ≤ t) (equal : q * base s + s.dilation * r = k * base s + s.dilation * t) :
    ∃ turns : Int, 0 ≤ turns ∧ t = r + turns * base s ∧ q = k + turns * s.dilation := by
  obtain ⟨left, right, bezout⟩ := s.bezout
  change left * base s + right * s.dilation = 1 at bezout
  have diff : s.dilation * (t - r) = (q - k) * base s := by
    rw [Int.mul_sub, Int.sub_mul]
    omega
  let turns := left * (t - r) + right * (q - k)
  have turn : t - r = turns * base s := by
    calc
      t - r = (left * base s + right * s.dilation) * (t - r) := by rw [bezout, Int.one_mul]
      _ = left * (t - r) * base s + right * (s.dilation * (t - r)) := by products
      _ = turns * base s := by rw [diff]; dsimp only [turns]; products
  have pos := base_pos s
  have turns_nonneg : 0 ≤ turns := by
    apply Classical.byContradiction
    intro neg
    have scale := Int.mul_le_mul_of_nonneg_right (show turns ≤ -1 by omega) (show 0 ≤ base s by omega)
    rw [Int.neg_mul, Int.one_mul] at scale
    omega
  refine ⟨turns, turns_nonneg, by omega, ?_⟩
  have cancel : (q - k) * base s = (turns * s.dilation) * base s := by
    rw [← diff, turn]
    ac_rfl
  have := Int.eq_of_mul_eq_mul_right (by omega : base s ≠ 0) cancel
  omega

private theorem order_digit {stride first second digit other : Int} (hs : 0 < stride)
    (lo : 0 ≤ digit) (hi : other < stride)
    (bound : first * stride + digit ≤ second * stride + other) : first ≤ second := by
  apply Classical.byContradiction
  intro contrary
  have scale := Int.mul_le_mul_of_nonneg_right (show second + 1 ≤ first by omega)
    (show 0 ≤ stride by omega)
  rw [Int.add_mul, Int.one_mul] at scale
  omega

theorem membership_iff {s : Family} (threshold : aperyThreshold s ≤ s.dilation)
    {level row col : Int} (good : Valid s row col) :
    Member s (value s level row col) ↔ max row col ≤ level := by
  obtain ⟨hr, hc, hh, rowBound⟩ := good
  have shape := s.rows_fit
  have widthPos : 0 < s.stride := by omega
  constructor
  · intro member
    by_cases large : s.stride ≤ level
    · omega
    obtain ⟨k, u, v, umin, uk, vmin, vk, equal⟩ := (rectangle s _).mp member
    have bounds := residue_bounds (s := s) (row := row) (col := col) ⟨hr, hc, hh, rowBound⟩
    have nonneg := Int.mul_nonneg umin (show 0 ≤ s.stride by omega)
    obtain ⟨turns, ht, offsets, depths⟩ := wraps bounds.2 (show 0 ≤ u*s.stride+v by omega) equal
    have steps := Int.mul_nonneg ht (show 0 ≤ s.dilation by have := dilation_pos s; omega)
    have addend := Int.mul_nonneg ht (show 0 ≤ base s by have := base_pos s; omega)
    have rowLe := order_digit widthPos hc (show v < s.stride by omega)
      (show row * s.stride + col ≤ u * s.stride + v by omega)
    let lifted := row + turns * (s.last + 1)
    let shift := turns * (s.stride - s.tail)
    have align : u * s.stride + v = lifted * s.stride + (col - shift) := by
      rw [offsets]
      dsimp only [lifted, shift, base]
      products
    have shiftPos := Int.mul_nonneg ht (show 0 ≤ s.stride - s.tail by have := s.tail_fit; omega)
    have rowHi := order_digit widthPos vmin (show col - shift < s.stride by omega)
      (show u * s.stride + v ≤ lifted * s.stride + (col - shift) by omega)
    have liftedBound := Int.mul_le_mul_of_nonneg_right rowHi (show 0 ≤ s.stride by omega)
    by_cases enough : col ≤ level
    · omega
    by_cases noTurn : turns = 0
    · have zero : shift = 0 := by simp [shift, noTurn]
      omega
    by_cases wide : s.stride - s.tail ≤ s.dilation
    · have shiftBound := Int.mul_le_mul_of_nonneg_left wide ht
      change shift ≤ turns * s.dilation at shiftBound
      omega
    have positiveTurn : 1 ≤ turns := by omega
    have oneBase := Int.mul_le_mul_of_nonneg_right positiveTurn (show 0 ≤ base s by have := base_pos s; omega)
    have oneStep := Int.mul_le_mul_of_nonneg_right positiveTurn (show 0 ≤ s.dilation by have := dilation_pos s; omega)
    rw [Int.one_mul] at oneBase oneStep
    have nonnegRow := Int.mul_nonneg hr (show 0 ≤ s.stride by omega)
    have extraRow : s.last < u := by
      apply Classical.byContradiction
      intro contrary
      have limit := Int.mul_le_mul_of_nonneg_right (show u ≤ s.last by omega) (show 0 ≤ s.stride by omega)
      change s.last*s.stride+s.tail ≤ turns*base s at oneBase
      have := s.tail_pos
      omega
    unfold aperyThreshold at threshold
    omega
  · intro height
    exact rectangle_intro s hr (by omega) hc (by omega)

theorem coordinates (s : Family) (number : Int) :
    ∃ level row col : Int, Valid s row col ∧ number = value s level row col := by
  obtain ⟨left, right, bezout⟩ := s.bezout
  change left * base s + right * s.dilation = 1 at bezout
  let residue := (right * number) % base s
  let quotient := (right * number) / base s
  let row := residue / s.stride
  let col := residue % s.stride
  have basePos := base_pos s
  have stridePos : 0 < s.stride := by have := s.rows_min; have := s.rows_fit; omega
  have rmin : 0 ≤ residue := Int.emod_nonneg _ (by omega)
  have rmax : residue < base s := Int.emod_lt_of_pos _ basePos
  have cmin : 0 ≤ col := Int.emod_nonneg _ (by omega)
  have cmax : col < s.stride := Int.emod_lt_of_pos _ stridePos
  have split : col + row * s.stride = residue := Int.emod_add_ediv' ..
  have main : residue + quotient * base s = right * number := Int.emod_add_ediv' ..
  have rpos : 0 ≤ row := Int.ediv_nonneg rmin (by omega)
  have rowBound : row ≤ s.last := order_digit stridePos cmin (other := s.tail - 1)
    (by have := s.tail_fit; omega) (by unfold base at rmax; omega)
  refine ⟨left * number + s.dilation * quotient, row, col, ⟨rpos, cmin, cmax, ?_⟩, ?_⟩
  · unfold base at rmax
    by_cases eq : row = s.last
    · exact Or.inr ⟨eq, by rw [eq] at split; omega⟩
    · exact Or.inl (by omega)
  · have offset : row * s.stride + col = residue := by omega
    unfold value
    rw [offset]
    calc
      number = (left * base s + right * s.dilation) * number := by rw [bezout, Int.one_mul]
      _ = (left * number) * base s + s.dilation * (right * number) := by products
      _ = _ := by rw [← main]; products

theorem coordinates_unique {s : Family} {q k i j u v : Int} (first : Valid s i j)
    (second : Valid s u v) (equal : value s q i j = value s k u v) : q = k ∧ i = u ∧ j = v := by
  have rb := residue_bounds first
  have tb := residue_bounds second
  obtain ⟨turns, positive, offsets, depths⟩ := wraps rb.2 tb.1 equal
  have bp := base_pos s
  have zero : turns = 0 := by
    by_cases one : 1 ≤ turns
    · have scale := Int.mul_le_mul_of_nonneg_right one (show 0 ≤ base s by omega)
      rw [Int.one_mul] at scale
      omega
    · omega
  rw [zero, Int.zero_mul, Int.add_zero] at offsets depths
  obtain ⟨_, jc, jh, _⟩ := first
  obtain ⟨_, vc, vh, _⟩ := second
  have hs : 0 < s.stride := by have := s.rows_fit; have := s.rows_min; omega
  have iu := order_digit hs jc vh (show i*s.stride+j ≤ u*s.stride+v by omega)
  have ui := order_digit hs vc jh (show u*s.stride+v ≤ i*s.stride+j by omega)
  have same : i = u := by omega
  exact ⟨depths, same, by rw [same] at offsets; omega⟩

private theorem value_add (s : Family) (q i j k u v : Int) :
    value s q i j + value s k u v = value s (q+k) (i+u) (j+v) := by unfold value; products

def Apery (s : Family) (number : Int) : Prop := Member s number ∧ ¬Member s (number-base s)

theorem apery_iff {s : Family} (threshold : aperyThreshold s ≤ s.dilation)
    {q i j : Int} (good : Valid s i j) :
    Apery s (value s q i j) ↔ q = max i j := by
  have subtract : value s q i j-base s = value s (q-1) i j := by unfold value; products
  rw [Apery, subtract, membership_iff threshold good, membership_iff threshold good]
  omega

private theorem positive_level (s : Family) {q i j : Int} (hi : 0 ≤ i) (hiq : i ≤ q)
    (hj : 0 ≤ j) (hjq : j ≤ q) (pos : 0 < value s q i j) : 1 ≤ q := by
  by_cases zero : q = 0
  · have iz : i = 0 := by omega
    have jz : j = 0 := by omega
    simp [value, zero, iz, jz] at pos
  · omega

theorem generators_irreducible (s : Family) {e f : Int} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) {x y : Int} (xp : 0 < x) (yp : 0 < y)
    (xm : Member s x) (ym : Member s y) : value s 1 e f ≠ x+y := by
  have size := s.rows_min
  have fit := s.rows_fit
  have good : Valid s e f := ⟨he, hf, by omega, Or.inl (by omega)⟩
  obtain ⟨q, i, j, hi, hiq, hj, hjq, rfl⟩ := (rectangle s _).mp xm
  obtain ⟨k, u, v, hu, huk, hv, hvk, rfl⟩ := (rectangle s _).mp ym
  have qpos := positive_level s hi hiq hj hjq xp
  have kpos := positive_level s hu huk hv hvk yp
  intro equal
  rw [value_add] at equal
  have high := Int.mul_nonneg (show 0 ≤ i+u by omega) (show 0 ≤ s.stride by omega)
  obtain ⟨turns, nonneg, _, levels⟩ := wraps (residue_bounds good).2
    (show 0 ≤ (i+u)*s.stride+(j+v) by omega) equal
  have := Int.mul_nonneg nonneg (show 0 ≤ s.dilation by have := dilation_pos s; omega)
  omega

private theorem member_add {s : Family} {x y : Int} (hx : Member s x) (hy : Member s y) :
    Member s (x+y) := by
  obtain ⟨q, i, j, hi, hiq, hj, hjq, rfl⟩ := (rectangle s _).mp hx
  obtain ⟨k, u, v, hu, huk, hv, hvk, rfl⟩ := (rectangle s _).mp hy
  rw [value_add]
  exact rectangle_intro s (by omega) (by omega) (by omega) (by omega)

private theorem check_generators (s : Family) (x : Int) : PseudoFrobenius s x ↔
    ¬Member s x ∧ ∀ e f : Int, 0 ≤ e → e ≤ 1 → 0 ≤ f → f ≤ 1 → Member s (x + value s 1 e f) := by
  constructor
  · rintro ⟨gap, all⟩
    refine ⟨gap, ?_⟩
    intro e f he he1 hf hf1
    have step := Int.mul_nonneg he (show 0 ≤ s.stride by have := s.rows_min; have := s.rows_fit; omega)
    have dist := Int.mul_nonneg (show 0 ≤ s.dilation by have := dilation_pos s; omega)
      (show 0 ≤ e*s.stride+f by omega)
    apply all _ _ (rectangle_intro s he he1 hf hf1)
    unfold value
    rw [Int.one_mul]
    have := base_pos s
    omega
  · rintro ⟨gap, generators⟩
    refine ⟨gap, ?_⟩
    intro increment pos member
    obtain ⟨k, u, v, hu, huk, hv, hvk, rfl⟩ := (rectangle s _).mp member
    have kpos := positive_level s hu huk hv hvk pos
    let e : Int := if u = k then 1 else 0
    let f : Int := if v = k then 1 else 0
    have ea : 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ u-e ∧ u-e ≤ k-1 := by dsimp [e]; split <;> omega
    have fa : 0 ≤ f ∧ f ≤ 1 ∧ 0 ≤ v-f ∧ v-f ≤ k-1 := by dsimp [f]; split <;> omega
    have remainder := rectangle_intro s ea.2.2.1 ea.2.2.2 fa.2.2.1 fa.2.2.2
    have combine := member_add (generators e f ea.1 ea.2.1 fa.1 fa.2.1) remainder
    rw [Int.add_assoc, value_add] at combine
    simpa only [show 1+(k-1) = k by omega,
      show e+(u-e) = u by omega, show f+(v-f) = v by omega] using combine

def Frontier (s : Family) (i j : Int) : Prop :=
  (i < s.last ∧ j = s.stride-1) ∨
  (i = s.last ∧ (j = s.tail-1 ∨ j < min (s.tail-1) s.last)) ∨
  (i = s.last-1 ∧ s.tail ≤ j ∧ j < s.last-1)

private theorem large_residue (s : Family) {level residue : Int} (height : s.stride-1 ≤ level)
    (lo : 0 ≤ residue) (hi : residue < base s) : Member s (level*base s+s.dilation*residue) := by
  have hp : 0 < s.stride := by have := s.rows_min; have := s.rows_fit; omega
  let row := residue / s.stride
  let col := residue % s.stride
  have hr : 0 ≤ row := Int.ediv_nonneg lo (by omega)
  have hc : 0 ≤ col := Int.emod_nonneg _ (by omega)
  have ch : col < s.stride := Int.emod_lt_of_pos _ hp
  have offset : col + row*s.stride = residue := Int.emod_add_ediv' ..
  have rh : row ≤ s.last := order_digit hp hc (other := s.tail-1) (by have := s.tail_fit; omega)
    (by unfold base at hi; omega)
  have := s.rows_fit
  have eq : residue = row*s.stride+col := by omega
  rw [eq]
  exact rectangle_intro s hr (by omega) hc (by omega)

private theorem frontier_step {s : Family} (threshold : frontierThreshold s ≤ s.dilation)
    {i j : Int} (good : Valid s i j) (edge : Frontier s i j)
    (e f : Int) (he : 0 ≤ e) (he1 : e ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    Member s (value s (max i j) (i+e) (j+f)) := by
  obtain ⟨hi, hj, jh, rows⟩ := good
  have ct := s.tail_fit
  have positive := dilation_pos s
  have tailPos := s.tail_pos
  let next := (i+e)*s.stride+(j+f)
  have rpos := Int.mul_nonneg (show 0 ≤ i+e by omega) (show 0 ≤ s.stride by omega)
  by_cases wrapped : base s ≤ next
  · have shifted : value s (max i j) (i+e) (j+f) = value s (max i j+s.dilation) 0 (next-base s) := by
      dsimp only [value, next]; products
    rw [shifted]
    by_cases carry : next-base s = s.stride
    · rw [carry]
      have recode : value s (max i j+s.dilation) 0 s.stride = value s (max i j+s.dilation) 1 0 := by
        simp [value]
      rw [recode]
      exact rectangle_intro s (by omega) (by omega) (by omega) (by omega)
    have small : next-base s ≤ max i j+s.dilation := by
      by_cases inside : i+e ≤ s.last
      · have limit := Int.mul_le_mul_of_nonneg_right inside (show 0 ≤ s.stride by omega)
        dsimp only [next, base]; omega
      have finalRow : i = s.last := by omega
      have advance : e = 1 := by omega
      have finalCol : j = s.tail-1 ∨ j < min (s.tail-1) s.last := by unfold Frontier at edge; omega
      dsimp only [next, base] at carry ⊢
      rw [finalRow, advance, Int.add_mul, Int.one_mul] at carry ⊢
      unfold frontierThreshold at threshold
      omega
    have bound := rectangle_intro (level := max i j+s.dilation) (row := 0) (col := next-base s) s
      (by omega) (by omega) (by omega) small
    exact bound
  · by_cases high : s.stride-1 ≤ max i j
    · exact large_residue s high (show 0 ≤ next by dsimp only [next]; omega) (by omega)
    have rowMax : i+e ≤ s.last := order_digit (by omega) (show 0 ≤ j+f by omega)
      (show s.tail-1 < s.stride by omega)
      (show (i+e)*s.stride+(j+f) ≤ s.last*s.stride+(s.tail-1) by dsimp only [base, next] at wrapped; omega)
    have atLast : i+e = s.last → j+f < s.tail := by
      intro eq
      dsimp only [base, next] at wrapped
      rw [eq] at wrapped
      omega
    unfold Frontier at edge
    exact rectangle_intro s (by omega) (by omega) (by omega) (by omega)

theorem pseudoFrobenius_iff {s : Family} (threshold : frontierThreshold s ≤ s.dilation)
    {q i j : Int} (good : Valid s i j) :
    PseudoFrobenius s (value s q i j) ↔ q+1 = max i j ∧ Frontier s i j := by
  rw [check_generators]
  have aperyBound : aperyThreshold s ≤ s.dilation := by have := thresholds_ordered s; omega
  constructor
  · rintro ⟨gap, steps⟩
    have bounded : ¬max i j ≤ q := fun h => gap ((membership_iff aperyBound good).mpr h)
    have atBase := steps 0 0 (by decide) (by decide) (by decide) (by decide)
    rw [value_add, Int.add_zero, Int.add_zero] at atBase
    have lower := (membership_iff aperyBound good).mp atBase
    refine ⟨by omega, ?_⟩
    have step (e f : Int) (he : 0 ≤ e) (he1 : e ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1)
        (still : Valid s (i+e) (j+f)) : max (i+e) (j+f) ≤ q+1 := by
      have imp := steps e f he he1 hf hf1
      rw [value_add] at imp
      exact (membership_iff aperyBound still).mp imp
    have right : Valid s i (j+1) → max i (j+1) ≤ q+1 := by simpa using step 0 1 (by decide) (by decide) (by decide) (by decide)
    have up : Valid s (i+1) j → max (i+1) j ≤ q+1 := by simpa using step 1 0 (by decide) (by decide) (by decide) (by decide)
    have diagonal := step 1 1 (by decide) (by decide) (by decide) (by decide)
    unfold Frontier
    obtain ⟨hi, hj, jh, rowBounds⟩ := good
    rcases rowBounds with inside | ⟨finalRow, lastCol⟩
    · by_cases top : j = s.stride-1
      · exact Or.inl ⟨inside, top⟩
      have after := right ⟨hi, by omega, by omega, Or.inl inside⟩
      by_cases earlier : i+1 < s.last
      · have conflict := diagonal ⟨by omega, by omega, by omega, Or.inl earlier⟩
        omega
      have penult : i+1 = s.last := by omega
      by_cases below : j < s.tail
      · have conflict := up ⟨by omega, hj, jh, Or.inr ⟨penult, below⟩⟩
        omega
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · refine Or.inr (Or.inl ⟨finalRow, ?_⟩)
      by_cases endCol : j = s.tail-1
      · exact Or.inl endCol
      have fit := s.tail_fit
      have after := right ⟨hi, by omega, by omega, Or.inr ⟨finalRow, by omega⟩⟩
      exact Or.inr (by omega)
  · rintro ⟨height, edge⟩
    refine ⟨fun member => (by have := (membership_iff aperyBound good).mp member; omega), ?_⟩
    intro e f he he1 hf hf1
    rw [value_add, height]
    exact frontier_step threshold good edge e f he he1 hf hf1

def typeSize (s : Family) : Int := s.last + 1 + min (s.tail-1) s.last + max 0 (s.last-1-s.tail)

theorem type_regimes (s : Family) : typeSize s =
    if s.last < s.tail then 2*s.last+1 else if s.last = s.tail then 2*s.last else 2*s.last-1 := by
  have := s.tail_pos
  unfold typeSize
  split <;> first | omega | split <;> omega

private def listedRow (s : Family) (t : Int) :=
  if t < s.last then t else if t < s.last+1+min (s.tail-1) s.last then s.last else s.last-1

private def listedCol (s : Family) (t : Int) :=
  if t < s.last then s.stride-1 else if t = s.last then s.tail-1 else
    if t < s.last+1+min (s.tail-1) s.last then t-s.last-1 else s.tail+(t-(s.last+1+min (s.tail-1) s.last))

private def gridIndex (s : Family) (i j : Int) :=
  if i = s.last then (if j = s.tail-1 then s.last else s.last+1+j) else
    if j = s.stride-1 then i else s.last+1+min (s.tail-1) s.last+(j-s.tail)

private theorem decode_index (s : Family) (t : Int) (lo : 0 ≤ t) (hi : t < typeSize s) :
    let i := listedRow s t; let j := listedCol s t
    Valid s i j ∧ Frontier s i j ∧ gridIndex s i j = t := by
  have := s.rows_min
  have := s.rows_fit
  have := s.tail_fit
  have := s.tail_pos
  unfold typeSize at hi
  dsimp only
  unfold listedRow listedCol Valid Frontier gridIndex
  by_cases first : t < s.last
  · simp only [if_pos first, if_neg (show t ≠ s.last by omega), if_true, if_pos rfl, and_true]; omega
  by_cases corner : t = s.last
  · have inner : t < s.last+1+min (s.tail-1) s.last := by omega
    simp only [if_neg first, if_pos corner, if_pos inner, if_true, if_pos rfl, true_and, and_true, true_or, or_true]; omega
  by_cases inner : t < s.last+1+min (s.tail-1) s.last
  · simp only [if_neg first, if_neg corner, if_pos inner, if_true, if_pos rfl, if_neg (show t-s.last-1 ≠ s.tail-1 by omega), true_and, and_true, true_or, or_true]; omega
  · have endCol : s.tail+(t-(s.last+1+min (s.tail-1) s.last)) ≠ s.stride-1 := by omega
    simp only [if_neg first, if_neg corner, if_neg inner, if_neg (show s.last-1 ≠ s.last by omega), if_neg endCol, true_and, and_true, true_or, or_true]; omega

private theorem encode_cell (s : Family) {i j : Int} (valid : Valid s i j) (edge : Frontier s i j) :
    let t := gridIndex s i j
    (0 ≤ t ∧ t < typeSize s) ∧ listedRow s t = i ∧ listedCol s t = j := by
  have := s.rows_min
  have := s.rows_fit
  have := s.tail_pos
  obtain ⟨hi, hj, jh, bounds⟩ := valid
  dsimp only
  unfold listedRow listedCol gridIndex typeSize
  rcases edge with ⟨inside, top⟩ | ⟨last, terminal | low⟩ | ⟨penult, long, low⟩
  · simp only [if_neg (show i ≠ s.last by omega), if_pos top, if_pos inside, true_and, and_true]; omega
  · subst i; subst j
    simp only [if_true, if_pos rfl, if_neg (show ¬s.last < s.last by omega),
      if_pos (show s.last < s.last+1+min (s.tail-1) s.last by omega), true_and, and_true]; omega
  · subst i
    have notEnd : j ≠ s.tail-1 := by omega
    simp only [if_true, if_pos rfl, if_neg notEnd, if_neg (show ¬s.last+1+j < s.last by omega),
      if_neg (show s.last+1+j ≠ s.last by omega), if_pos (show s.last+1+j < s.last+1+min (s.tail-1) s.last by omega), true_and, and_true]
    omega
  · let t := s.last+1+min (s.tail-1) s.last+(j-s.tail)
    simp only [if_neg (show i ≠ s.last by omega), if_neg (show j ≠ s.stride-1 by omega),
      if_neg (show ¬t < s.last by dsimp [t]; omega), if_neg (show t ≠ s.last by dsimp [t]; omega),
      if_neg (show ¬t < s.last+1+min (s.tail-1) s.last by dsimp [t]; omega)]
    omega

def listedGap (s : Family) (index : Fin (typeSize s).toNat) : Int :=
  let i := listedRow s index.val; let j := listedCol s index.val
  value s (max i j-1) i j

private theorem type_cast (s : Family) : ((typeSize s).toNat : Int) = typeSize s := by
  apply Int.toNat_of_nonneg
  have := s.rows_min
  rw [type_regimes]
  split <;> first | omega | split <;> omega

theorem all_indices_are_pseudo (s : Family) (threshold : frontierThreshold s ≤ s.dilation)
    (index : Fin (typeSize s).toNat) :
    PseudoFrobenius s (listedGap s index) := by
  have bound := index.isLt
  have := type_cast s
  have facts := decode_index s index.val (by omega) (by omega)
  exact (pseudoFrobenius_iff threshold facts.1).mpr ⟨by omega, facts.2.1⟩

theorem enumeration_injective (s : Family) {a b : Fin (typeSize s).toNat}
    (equal : listedGap s a = listedGap s b) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  have := type_cast s
  have first := decode_index s a.val (by omega) (by omega)
  have second := decode_index s b.val (by omega) (by omega)
  have same := coordinates_unique first.1 second.1 equal
  have indices := first.2.2
  rw [same.2.1, same.2.2, second.2.2] at indices
  exact Fin.ext (by omega)

theorem type_exact (s : Family) (threshold : frontierThreshold s ≤ s.dilation) (gap : Int) : PseudoFrobenius s gap ↔
    ∃ index : Fin (typeSize s).toNat, listedGap s index = gap ∧
      ∀ other : Fin (typeSize s).toNat, listedGap s other = gap → other = index := by
  constructor
  · intro pseudo
    obtain ⟨q, i, j, valid, eq⟩ := coordinates s gap
    rw [eq] at pseudo
    obtain ⟨height, edge⟩ := (pseudoFrobenius_iff threshold valid).mp pseudo
    have encoded := encode_cell s valid edge
    let t := gridIndex s i j
    have lo : 0 ≤ t := encoded.1.1
    have castT := Int.toNat_of_nonneg lo
    have castSize := type_cast s
    let index : Fin (typeSize s).toNat := ⟨t.toNat, by omega⟩
    have cast : (index.val : Int) = t := by dsimp [index]; omega
    have hit : listedGap s index = gap := by
      dsimp only [listedGap]
      rw [cast, encoded.2.1, encoded.2.2, show max i j-1=q by omega, eq]
    exact ⟨index, hit, fun other h => enumeration_injective s (h.trans hit.symm)⟩
  · rintro ⟨index, rfl, _⟩
    exact all_indices_are_pseudo s threshold index

end TruncatedSemigroup

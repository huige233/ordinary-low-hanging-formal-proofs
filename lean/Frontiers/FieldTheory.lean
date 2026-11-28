import Std

set_option autoImplicit false

namespace Frontiers.FieldTheory

open Lean.Grind

structure Matrix2 (Scalar : Type) where
  topLeft : Scalar
  topRight : Scalar
  bottomLeft : Scalar
  bottomRight : Scalar
  deriving DecidableEq, Repr

variable {Scalar : Type} [CommRing Scalar]

def identity : Matrix2 Scalar := ⟨1, 0, 0, 1⟩

def mul (first second : Matrix2 Scalar) : Matrix2 Scalar :=
  ⟨first.topLeft * second.topLeft + first.topRight * second.bottomLeft,
   first.topLeft * second.topRight + first.topRight * second.bottomRight,
   first.bottomLeft * second.topLeft + first.bottomRight * second.bottomLeft,
   first.bottomLeft * second.topRight + first.bottomRight * second.bottomRight⟩

def trace (matrix : Matrix2 Scalar) : Scalar := matrix.topLeft + matrix.bottomRight

def determinant (matrix : Matrix2 Scalar) : Scalar :=
  matrix.topLeft * matrix.bottomRight - matrix.topRight * matrix.bottomLeft

def floquetPolynomial (matrix : Matrix2 Scalar) (multiplier : Scalar) : Scalar :=
  multiplier ^ 2 - trace matrix * multiplier + determinant matrix

omit [CommRing Scalar] in
private theorem matrix_ext {first second : Matrix2 Scalar}
    (topLeft : first.topLeft = second.topLeft) (topRight : first.topRight = second.topRight)
    (bottomLeft : first.bottomLeft = second.bottomLeft)
    (bottomRight : first.bottomRight = second.bottomRight) : first = second := by
  cases first
  cases second
  simp_all

private theorem mul_assoc (left middle right : Matrix2 Scalar) :
    mul (mul left middle) right = mul left (mul middle right) := by
  apply matrix_ext <;> dsimp [mul] <;> grind

private theorem trace_comm (first second : Matrix2 Scalar) :
    trace (mul first second) = trace (mul second first) := by
  dsimp [trace, mul]
  grind

private theorem det_mul (first second : Matrix2 Scalar) :
    determinant (mul first second) = determinant first * determinant second := by
  dsimp [determinant, mul]
  grind

private theorem trace_square_mul (first second : Matrix2 Scalar) :
    trace (mul first (mul first second)) =
      trace first * trace (mul first second) - determinant first * trace second := by
  dsimp [trace, determinant, mul]
  grind

abbrev Word := List Bool

def monodromy (first second : Matrix2 Scalar) : Word → Matrix2 Scalar
  | [] => identity
  | letter :: rest => mul (if letter then second else first) (monodromy first second rest)

private theorem monodromy_append (first second : Matrix2 Scalar) (left right : Word) :
    monodromy first second (left ++ right) =
      mul (monodromy first second left) (monodromy first second right) := by
  induction left with
  | nil =>
    apply matrix_ext <;> dsimp [identity, mul, monodromy] <;> grind
  | cons letter rest previous => simp only [List.cons_append, monodromy, previous, mul_assoc]

def blockAB : Word := [false, true]
def blockBA : Word := [true, false]
def blockP : Word := blockAB ++ blockBA
def blockQ : Word := blockBA ++ blockAB
def twinLeft : Word := blockP ++ (blockP ++ blockQ)
def twinRight : Word := blockP ++ (blockQ ++ blockQ)

private theorem block_invariants (first second : Matrix2 Scalar) :
    trace (monodromy first second blockP) = trace (monodromy first second blockQ) ∧
    determinant (monodromy first second blockP) = determinant (monodromy first second blockQ) := by
  simp only [blockP, blockQ, monodromy_append, det_mul]
  exact ⟨trace_comm _ _, by grind⟩

theorem twin_trace (first second : Matrix2 Scalar) :
    trace (monodromy first second twinLeft) = trace (monodromy first second twinRight) := by
  obtain ⟨sameTrace, sameDet⟩ := block_invariants first second
  let firstBlock := monodromy first second blockP
  let secondBlock := monodromy first second blockQ
  change trace firstBlock = trace secondBlock at sameTrace
  change determinant firstBlock = determinant secondBlock at sameDet
  simp only [twinLeft, twinRight, monodromy_append]
  change trace (mul firstBlock (mul firstBlock secondBlock)) =
    trace (mul firstBlock (mul secondBlock secondBlock))
  rw [trace_comm firstBlock (mul secondBlock secondBlock), mul_assoc,
    trace_square_mul, trace_square_mul, trace_comm secondBlock firstBlock, sameTrace, sameDet]

theorem twin_floquet (first second : Matrix2 Scalar) (multiplier : Scalar) :
    floquetPolynomial (monodromy first second twinLeft) multiplier =
      floquetPolynomial (monodromy first second twinRight) multiplier := by
  have sameDet := (block_invariants first second).2
  unfold floquetPolynomial
  rw [twin_trace]
  simp only [twinLeft, twinRight, monodromy_append, det_mul, sameDet]

def site (parameter : Scalar) : Matrix2 Scalar := ⟨parameter, -1, 1, 0⟩

def difference (first second : Matrix2 Scalar) : Matrix2 Scalar :=
  ⟨first.topLeft - second.topLeft, first.topRight - second.topRight,
   first.bottomLeft - second.bottomLeft, first.bottomRight - second.bottomRight⟩

theorem anchored_difference (alpha beta : Scalar) :
    difference (monodromy (site alpha) (site beta) twinLeft)
        (monodromy (site alpha) (site beta) twinRight) =
      ⟨-(alpha - beta) * (alpha + beta), (alpha - beta) * (alpha * beta),
       -(alpha - beta) * (alpha * beta), (alpha - beta) * (alpha + beta)⟩ := by
  apply matrix_ext <;>
    dsimp [difference, monodromy, twinLeft, twinRight, blockP, blockQ, blockAB, blockBA, site,
      identity, mul] <;> grind

def boundaryOutput (matrix : Matrix2 Scalar) : Scalar × Scalar :=
  (matrix.topLeft, matrix.bottomLeft)

theorem boundary_separates (alpha beta : Scalar)
    (domain : ∀ left right : Scalar, left * right = 0 → left = 0 ∨ right = 0)
    (contrast : alpha ≠ beta) :
    boundaryOutput (monodromy (site alpha) (site beta) twinLeft) ≠
      boundaryOutput (monodromy (site alpha) (site beta) twinRight) := by
  intro equalOutput
  have top := congrArg Matrix2.topLeft (anchored_difference alpha beta)
  have bottom := congrArg Matrix2.bottomLeft (anchored_difference alpha beta)
  have sameTop := congrArg Prod.fst equalOutput
  have sameBottom := congrArg Prod.snd equalOutput
  dsimp [boundaryOutput] at sameTop sameBottom
  dsimp [difference] at top bottom
  have nonzero : -(alpha - beta) ≠ 0 := by grind
  have sumZero : alpha + beta = 0 :=
    (domain _ _ (by rw [← top, sameTop]; grind)).resolve_left nonzero
  have productZero : alpha * beta = 0 :=
    (domain _ _ (by rw [← bottom, sameBottom]; grind)).resolve_left nonzero
  rcases domain _ _ productZero with firstZero | secondZero <;> grind

def boundaryGap (midpoint halfContrast : Scalar) : Scalar :=
  let leftSite := site (midpoint + halfContrast)
  let rightSite := site (midpoint - halfContrast)
  let response := difference (monodromy leftSite rightSite twinLeft)
    (monodromy leftSite rightSite twinRight)
  response.topLeft ^ 2 + response.bottomLeft ^ 2

theorem gap_formula (midpoint halfContrast : Scalar) :
    boundaryGap midpoint halfContrast =
      (2 * halfContrast) ^ 2 * (4 * midpoint ^ 2 + (midpoint ^ 2 - halfContrast ^ 2) ^ 2) := by
  simp only [boundaryGap]
  rw [anchored_difference]
  dsimp
  grind

section SharpGap

variable [LE Scalar] [LT Scalar] [Std.LawfulOrderLT Scalar] [Std.IsLinearOrder Scalar]
  [OrderedRing Scalar]

theorem weak_contrast_bound (midpoint halfContrast : Scalar) (small : halfContrast ^ 2 ≤ 2) :
    (2 * halfContrast) ^ 2 * (halfContrast ^ 2) ^ 2 ≤ boundaryGap midpoint halfContrast := by
  apply OrderedAdd.sub_nonneg_iff.mp
  have remainder : boundaryGap midpoint halfContrast -
      (2 * halfContrast) ^ 2 * (halfContrast ^ 2) ^ 2 =
      (2 * halfContrast) ^ 2 * (midpoint ^ 2 * (midpoint ^ 2 + 2 * (2 - halfContrast ^ 2))) := by
    rw [gap_formula]
    grind
  rw [remainder]
  have square : 0 ≤ midpoint ^ 2 := OrderedRing.sq_nonneg
  exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg (OrderedRing.mul_nonneg square (by grind))

theorem weak_contrast_equality (midpoint halfContrast : Scalar) (small : halfContrast ^ 2 ≤ 2)
    (contrast : halfContrast ≠ 0) :
    boundaryGap midpoint halfContrast = (2 * halfContrast) ^ 2 * (halfContrast ^ 2) ^ 2 ↔
      midpoint = 0 := by
  constructor
  · intro equality
    apply Classical.byContradiction
    intro nonzero
    have midPositive := OrderedRing.sq_pos nonzero
    have factorPositive : 0 < midpoint ^ 2 + 2 * (2 - halfContrast ^ 2) := by grind
    have scalePositive : 0 < (2 * halfContrast) ^ 2 := OrderedRing.sq_pos (by grind)
    have positive := OrderedRing.mul_pos scalePositive (OrderedRing.mul_pos midPositive factorPositive)
    rw [gap_formula] at equality
    grind
  · intro atZero
    rw [atZero, gap_formula]
    grind

theorem strong_contrast_bound (midpoint halfContrast : Scalar) :
    (2 * halfContrast) ^ 2 * (4 * halfContrast ^ 2 - 4) ≤ boundaryGap midpoint halfContrast := by
  apply OrderedAdd.sub_nonneg_iff.mp
  have remainder : boundaryGap midpoint halfContrast -
      (2 * halfContrast) ^ 2 * (4 * halfContrast ^ 2 - 4) =
      (2 * halfContrast) ^ 2 * (midpoint ^ 2 - halfContrast ^ 2 + 2) ^ 2 := by
    rw [gap_formula]
    grind
  rw [remainder]
  exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg

theorem strong_contrast_equality (midpoint halfContrast : Scalar) (contrast : halfContrast ≠ 0) :
    boundaryGap midpoint halfContrast = (2 * halfContrast) ^ 2 * (4 * halfContrast ^ 2 - 4) ↔
      midpoint ^ 2 = halfContrast ^ 2 - 2 := by
  constructor
  · intro equality
    apply Classical.byContradiction
    intro unequal
    have scalePositive : 0 < (2 * halfContrast) ^ 2 := OrderedRing.sq_pos (by grind)
    have residualPositive : 0 < (midpoint ^ 2 - halfContrast ^ 2 + 2) ^ 2 :=
      OrderedRing.sq_pos (by grind)
    have positive := OrderedRing.mul_pos scalePositive residualPositive
    rw [gap_formula] at equality
    grind
  · intro matching
    rw [gap_formula, matching]
    grind

theorem strong_contrast_attainment (halfContrast : Scalar) (large : 2 ≤ halfContrast ^ 2)
    (squareRoot : ∀ value : Scalar, 0 ≤ value → ∃ root : Scalar, root ^ 2 = value) :
    ∃ midpoint : Scalar, boundaryGap midpoint halfContrast =
      (2 * halfContrast) ^ 2 * (4 * halfContrast ^ 2 - 4) := by
  obtain ⟨midpoint, matching⟩ := squareRoot (halfContrast ^ 2 - 2) (by grind)
  exact ⟨midpoint, (strong_contrast_equality midpoint halfContrast (by intro zero; rw [zero] at large; grind)).2 matching⟩

end SharpGap

def rotations (word : Word) : List Word :=
  (List.range (word.length + 1)).map fun offset => word.drop offset ++ word.take offset

def orbit (word : Word) : List Word := rotations word ++ rotations word.reverse

def sameBracelet (left right : Word) : Prop :=
  ∃ common, common ∈ orbit left ∧ common ∈ orbit right

private theorem sameBracelet_iff (left right : Word) :
    sameBracelet left right ↔ (orbit left).any (fun word => (orbit right).contains word) = true := by
  simp [sameBracelet, List.any_eq_true]

theorem twins_inequivalent : ¬ sameBracelet twinLeft twinRight := by
  rw [sameBracelet_iff]
  decide

def probe (word : Word) : Int := trace (monodromy (site 3) (site 4) word)

private def decode : Nat → Nat → Word
  | 0, _ => []
  | count + 1, code => (code % 2 == 1) :: decode count (code / 2)

private def probeHints : Nat → Array Nat
  | 0 => #[0]
  | 1 => #[0, 1]
  | 2 => #[0, 2, 3]
  | 3 => #[0, 4, 6, 7]
  | 4 => #[0, 8, 12, 10, 14, 15]
  | 5 => #[0, 16, 24, 20, 28, 26, 30, 31]
  | 6 => #[0, 32, 48, 40, 36, 56, 52, 42, 60, 58, 54, 62, 63]
  | 7 => #[0, 64, 96, 80, 72, 112, 104, 100, 84, 120, 116, 108, 106, 124, 122, 118,
      126, 127]
  | 8 => #[0, 128, 192, 160, 144, 136, 224, 208, 200, 168, 164, 240, 232, 216, 228, 204,
      180, 212, 170, 248, 244, 236, 234, 218, 252, 250, 246, 238, 254, 255]
  | 9 => #[0, 256, 384, 320, 288, 272, 448, 416, 400, 392, 336, 328, 292, 480, 464, 432,
      456, 408, 360, 424, 420, 404, 340, 496, 488, 472, 484, 460, 372, 468, 436, 428,
      426, 504, 500, 492, 476, 490, 474, 438, 508, 506, 502, 494, 510, 511]
  | 10 => #[0, 512, 768, 640, 576, 544, 528, 896, 832, 800, 784, 672, 656, 648, 584, 960,
      928, 864, 912, 904, 816, 792, 720, 848, 712, 840, 808, 804, 680, 676, 660, 992,
      976, 944, 968, 920, 744, 936, 872, 856, 932, 916, 868, 820, 724, 852, 682, 1008,
      1000, 984, 952, 996, 972, 924, 756, 980, 884, 948, 940, 876, 938, 874, 858, 1016,
      1012, 1004, 988, 1002, 986, 954, 950, 1020, 1018, 1014, 1006, 990, 1022, 1023]
  | 11 => #[0, 1024, 1536, 1280, 1152, 1088, 1056, 1792, 1664, 1600, 1568, 1552, 1344, 1312, 1296, 1168,
      1160, 1920, 1856, 1728, 1824, 1808, 1632, 1584, 1440, 1696, 1424, 1680, 1616, 1672, 1576, 1224,
      1608, 1360, 1352, 1320, 1316, 1984, 1952, 1888, 1936, 1928, 1840, 1816, 1488, 1872, 1744, 1712,
      1480, 1864, 1832, 1736, 1640, 1688, 1828, 1636, 1448, 1704, 1444, 1700, 1684, 1620, 1364, 2016,
      2000, 1968, 1904, 1992, 1944, 1848, 1512, 1960, 1768, 1896, 1880, 1956, 1940, 1752, 1892, 1652,
      1844, 1740, 1492, 1876, 1460, 1748, 1716, 1708, 1706, 2032, 2024, 2008, 1976, 2020, 1996, 1948,
      1524, 2004, 1780, 1972, 1908, 1964, 1884, 1772, 1900, 1962, 1898, 1882, 1754, 2040, 2036, 2028,
      2012, 1980, 2026, 2010, 1978, 1974, 1910, 2044, 2042, 2038, 2030, 2014, 2046, 2047]
  | 12 => #[0, 2048, 3072, 2560, 2304, 2176, 2112, 2080, 3584, 3328, 3200, 3136, 3104, 2688, 2624, 2592,
      2576, 2336, 2320, 2184, 3840, 3712, 3456, 3648, 3616, 3600, 3264, 3168, 3120, 2880, 3392, 2848,
      3360, 3232, 2832, 3344, 3152, 2448, 3216, 3208, 3144, 2720, 2704, 2640, 2696, 2600, 2376, 2632,
      2340, 3968, 3904, 3776, 3872, 3856, 3680, 3632, 2976, 3744, 3488, 3424, 2960, 3728, 3664, 3720,
      3624, 3472, 3280, 3376, 3464, 3176, 2504, 3656, 3272, 3224, 2896, 3408, 2888, 2760, 3400, 2856,
      3368, 3240, 3364, 3236, 2728, 2724, 2708, 4032, 4000, 3936, 3808, 3984, 3976, 3888, 3696, 3864,
      3640, 3024, 3920, 3536, 3792, 3760, 3504, 3016, 3912, 3880, 3528, 3784, 3304, 3688, 3736, 3672,
      3876, 3480, 3684, 3276, 2984, 3752, 2920, 3496, 3432, 3416, 2980, 3748, 3732, 3668, 3492, 3428,
      3476, 2868, 3380, 3284, 2772, 2900, 3412, 2730, 4064, 4048, 4016, 3952, 4040, 3992, 3896, 3048,
      4008, 3560, 3944, 3816, 3928, 3768, 4004, 3988, 3544, 3800, 3940, 3812, 3316, 3892, 3700, 3788,
      3692, 3028, 3924, 2996, 3540, 3796, 3444, 3764, 3756, 3508, 3500, 3754, 3498, 3434, 4080, 4072,
      4056, 4024, 3960, 4068, 4044, 3996, 3900, 3060, 4052, 3572, 4020, 3828, 3956, 4012, 3932, 3564,
      3948, 3820, 3804, 4010, 3946, 3930, 3818, 3770, 3546, 3802, 3510, 4088, 4084, 4076, 4060, 4028,
      4074, 4058, 4026, 3962, 4022, 3958, 3822, 4092, 4090, 4086, 4078, 4062, 4030, 4094, 4095]
  | _ => #[]

private def lookupHint (count : Nat) (value : Int) (hints : Array Nat) : Nat → Nat → Nat → Word
  | 0, _, _ => []
  | fuel + 1, low, high =>
    let middle := (low + high) / 2
    let word := decode count (hints[middle]?.getD 0)
    let pivot := probe word
    if value = pivot then word else
      if value < pivot then lookupHint count value hints fuel low middle
      else lookupHint count value hints fuel (middle + 1) high

private def representative (count : Nat) (value : Int) : Word :=
  let hints := probeHints count
  lookupHint count value hints (count + 1) 0 hints.size

private def isTwin (word : Word) : Bool :=
  (orbit word).contains twinLeft || (orbit word).contains twinRight

private def checkWord (count : Nat) (word : Word) : Bool :=
  let value := probe word
  if count = 12 ∧ value = probe twinLeft then isTwin word
  else (orbit word).contains (representative count value)

private def checkTree (count : Nat) : Nat → Word → Bool
  | 0, suffix => checkWord count suffix
  | remaining + 1, suffix =>
    checkTree count remaining (false :: suffix) && checkTree count remaining (true :: suffix)

private theorem tree_sound (count : Nat) (letters suffix : Word)
    (verified : checkTree count letters.length suffix = true) :
    checkWord count (letters.reverse ++ suffix) = true := by
  induction letters generalizing suffix with
  | nil => exact verified
  | cons letter rest ih =>
    simp only [List.length_cons, checkTree, Bool.and_eq_true] at verified
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    cases letter
    · exact ih _ verified.1
    · exact ih _ verified.2

private def checkLevel (count : Nat) : Bool := checkTree count count []

private theorem checkBranch (count remaining : Nat) (suffix : Word)
    (first : checkTree count remaining (false :: suffix) = true)
    (second : checkTree count remaining (true :: suffix) = true) :
    checkTree count (remaining + 1) suffix = true := Bool.and_eq_true_iff.mpr ⟨first, second⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedLevel (count : Nat) (bounded : count ≤ 12) : checkLevel count = true := by
  obtain (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) :
      count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 ∨
      count = 7 ∨ count = 8 ∨ count = 9 ∨ count = 10 ∨ count = 11 ∨ count = 12 := by omega
  all_goals unfold checkLevel
  iterate 6 (all_goals try apply checkBranch)
  all_goals as_aux_lemma => decide +kernel

private theorem checkedWord (word : Word) (count : Nat) (length : word.length = count)
    (bounded : count ≤ 12) : checkWord count word = true := by
  have checked := checkedLevel count bounded
  have checkedTree : checkTree count word.reverse.length [] = true := by simpa [length, checkLevel] using checked
  simpa using tree_sound count word.reverse [] checkedTree

theorem short_probe_separates (left right : Word) (sameLength : right.length = left.length)
    (short : left.length < 12) (equalProbe : probe left = probe right) : sameBracelet left right := by
  have notTwelve : left.length ≠ 12 := by omega
  have leftCheck := checkedWord left left.length rfl (by omega)
  have rightCheck := checkedWord right left.length sameLength (by omega)
  simp only [checkWord, notTwelve, false_and, if_false, List.contains_iff_mem] at leftCheck rightCheck
  exact ⟨_, leftCheck, equalProbe ▸ rightCheck⟩

theorem period_twelve_classification (left right : Word) (leftLength : left.length = 12)
    (rightLength : right.length = 12) (equalProbe : probe left = probe right) :
    sameBracelet left right ∨
      ((twinLeft ∈ orbit left ∨ twinRight ∈ orbit left) ∧
       (twinLeft ∈ orbit right ∨ twinRight ∈ orbit right)) := by
  have leftCheck := checkedWord left 12 leftLength (by decide)
  have rightCheck := checkedWord right 12 rightLength (by decide)
  by_cases exceptional : probe right = probe twinLeft
  · right
    have sameExceptional := equalProbe.trans exceptional
    simpa only [checkWord, sameExceptional, exceptional, and_self, if_true, isTwin, Bool.or_eq_true,
      List.contains_iff_mem] using And.intro leftCheck rightCheck
  · left
    have notExceptional : probe left ≠ probe twinLeft := by rwa [equalProbe]
    simp only [checkWord, exceptional, notExceptional, and_false, if_false,
      List.contains_iff_mem] at leftCheck rightCheck
    exact ⟨_, leftCheck, equalProbe ▸ rightCheck⟩

end Frontiers.FieldTheory

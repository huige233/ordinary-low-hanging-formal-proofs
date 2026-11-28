import EvenPacking.Geometry
import EvenPacking.Count
import EvenPacking.Pattern
import EvenPacking.Parameters
import EvenPacking.Palette

namespace GeneralPacking

def IsColoring (p s colors : Nat) (f : Int → Nat) : Prop :=
  (∀ x, f x < colors) ∧
  (∀ x y, x<y → f x=0 → f y=0 → ¬ SingleStep (2*(p:Int)) x y) ∧
  (∀ x y, x<y → f x≠0 → f x=f y → ¬ ∃ n, n ≤ s ∧ Walk (2*(p:Int)) x n y)

private theorem period_pos (p s : Nat) (hp : 1 ≤ p) : 0 < period p s := by
  unfold period
  omega

theorem coloring_lower_of_radius (p s colors : Nat) (hp : 1 ≤ p) (hs : p ≤ s+1)
    (f : Int → Nat) (hf : IsColoring p s colors f) :
    (p+1)*period p s ≤ (2*p+1)*(colors-1) := by
  obtain ⟨bounded,low,high⟩ := hf
  apply palette_lower p (period p s) colors (by omega) (fun i => f (i:Int)) (fun i => bounded _)
  · intro a b hab ha hb
    have edge := low (a:Int) (b:Int) (by omega) ha hb
    unfold SingleStep at edge
    omega
  · intro a b hab hn he
    have nodes := high (a:Int) (b:Int) (by omega) hn he
    by_cases separated : period p s ≤ b-a
    · exact separated
    · exact False.elim (nodes (reach_iff_walk.mp (reach_short_of_radius p s hp hs (a:Int) (b:Int)
        (by omega) (by omega))))

theorem congruent_gap {x y width : Int} (hw : 0 < width) (ordered : x < y)
    (residues : x%width=y%width) : y-x=width ∨ 2*width≤y-x := by
  let k := y/width-x/width
  have diff : y-x=width*k := by
    dsimp only [k]
    rw [Int.mul_sub]
    have left := Int.emod_add_ediv x width
    have right := Int.emod_add_ediv y width
    omega
  have positive : 0 < k := by
    by_cases h : 0 < k
    · exact h
    · have bad := Int.mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show 0 ≤ width by omega)
      rw [Int.mul_zero] at bad
      omega
  by_cases one : k=1
  · left; simpa only [one,Int.mul_one] using diff
  · right
    have multiple := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show 0 ≤ width by omega)
    rw [Int.mul_comm width 2] at multiple
    omega

theorem block_coloring (p s colors width : Nat) (mask : List Bool) (hw : 0 < width)
    (length : mask.length = width) (capacity : 1+(mask.length-mask.count true) ≤ colors)
    (independent : ∀ i j : Int, i < j →
      mask.getD ((i % (mask.length:Int)).toNat) false = true →
      mask.getD ((j % (mask.length:Int)).toNat) false = true → j-i ≠ 1 ∧ j-i ≠ 2*(p:Int))
    (forbidden : ∀ x y : Int, y-x = (width:Int) ∨ 2*(width:Int) ≤ y-x →
      ¬ ReachWithin (2*(p:Int)) s x y) : ∃ f, IsColoring p s colors f := by
  let idx (x : Int) := (x%(width:Int)).toNat
  have positive : 0 < (width:Int) := by omega
  have castIdx (x : Int) : (idx x:Int)=x%(width:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have idxBound (x : Int) : idx x < mask.length := by
    rw [length]
    have := castIdx x
    have := Int.emod_lt_of_pos x positive
    omega
  let f (x : Int) := maskLabel mask (idx x)
  refine ⟨f,fun x => Nat.lt_of_lt_of_le (maskLabel_lt mask _ (idxBound x)) capacity,?_,?_⟩
  · intro x y xy hx hy edge
    have lowAt (z : Int) (hz : f z=0) : mask.getD ((z%(mask.length:Int)).toNat) false = true := by
      rw [length]
      exact (maskLabel_zero_iff mask (idx z)).mp hz
    have separated := independent x y xy (lowAt x hx) (lowAt y hy)
    unfold SingleStep at edge
    omega
  · intro x y xy nonzero same walk
    have eql := maskLabel_injective mask (idx x) (idx y) (idxBound x) (idxBound y) nonzero same
    have residues : x%(width:Int)=y%(width:Int) :=
      (castIdx x).symm.trans ((congrArg (fun a : Nat => (a:Int)) eql).trans (castIdx y))
    exact (forbidden x y (congruent_gap positive xy residues)) (reach_iff_walk.mpr walk)

private theorem coloring_upper (p s colors : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s)
    (enough : (p+1)*period p s ≤ (2*p+1)*(colors-1)) : ∃ f, IsColoring p s colors f := by
  let width := period p s
  have widthPos := period_pos p s hp
  obtain ⟨A,B,hB,blocks,mass⟩ := period_decomposition p s hp hs
  let mask := blockPattern p A B
  have length : mask.length=width := (blockPattern_length p A B hp).trans blocks.symm
  have count : mask.count true=p*A+(p-1)*B := blockPattern_count p A B
  have capacity : 1+(mask.length-mask.count true) ≤ colors := by
    rw [length,count]
    exact (palette_capacity p width _ B colors widthPos hB mass).mpr enough
  exact block_coloring p s colors width mask widthPos length capacity
    (blockPattern_independent p A B hp) (not_reach_period p s hp hs)

theorem packing_threshold (p s colors : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) :
    (∃ f, IsColoring p s colors f) ↔ (p+1)*period p s ≤ (2*p+1)*(colors-1) := by
  constructor
  · rintro ⟨f,hf⟩
    exact coloring_lower_of_radius p s colors hp (by omega) f hf
  · exact coloring_upper p s colors hp hs

def chromaticNumber (p s : Nat) : Nat := 1+((p+1)*period p s+2*p)/(2*p+1)

theorem round_threshold (p s colors : Nat) (hp : 1 ≤ p) :
    (p+1)*period p s ≤ (2*p+1)*(colors-1) ↔ chromaticNumber p s ≤ colors := by
  let num := (p+1)*period p s
  let den := 2*p+1
  have pos : 0 < num := Nat.mul_pos (Nat.zero_lt_succ p) (period_pos p s hp)
  have denPos : 0 < den := by dsimp [den]; omega
  cases colors with
  | zero =>
    change num ≤ den*0 ↔ 1+(num+2*p)/den ≤ 0
    rw [Nat.mul_zero]
    constructor
    · intro bad; exact (Nat.not_le_of_gt pos bad).elim
    · intro bad
      have impossible := Nat.le_trans (Nat.le_add_right 1 _) bad
      exact (Nat.not_succ_le_zero 0 impossible).elim
  | succ other =>
    change num ≤ den*other ↔ 1+(num+2*p)/den ≤ other+1
    have round := Nat.div_lt_iff_lt_mul (x := num+2*p) (y := other+1) denPos
    rw [Nat.add_mul other 1 den, Nat.one_mul, Nat.mul_comm other den] at round
    omega

theorem even_packing_exact (p s colors : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) :
    (∃ f, IsColoring p s colors f) ↔ chromaticNumber p s ≤ colors :=
  (packing_threshold p s colors hp hs).trans (round_threshold p s colors hp)

end GeneralPacking

import EvenPacking.Geometry

namespace NextGraph

open GeneralPacking (period ReachWithin Walk reach_iff_walk reach_short_of_radius max_displacement)

theorem period_sub (p : Nat) (hp : 4 ≤ p) : period p (2*p-4) = p*(2*p-5) := by
  have h : 2*p-4+1-p = p-3 := by omega
  unfold period
  rw [h]
  simp [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm]
  have enough : p*6 ≤ p*(p*2) := Nat.mul_le_mul_left p (by omega)
  rw [← Nat.sub_add_comm enough]
  omega

def width (p : Nat) : Nat := period p (2*p-4)+1

private theorem cast_width {p : Nat} (hp : 4 ≤ p) :
    (width p:Int) = (2*(p:Int))*((p:Int)-3)+p+1 := by
  simp only [width, period, Int.ofNat_add, Int.ofNat_mul]
  have h : ((2*p-4+1-p:Nat):Int)=(p:Int)-3 := by omega
  rw [h]
  rfl

private theorem double_width {p : Nat} (hp : 4 ≤ p) :
    2*(width p:Int) = (2*(p:Int))*(2*((p:Int)-3)+1)+2 := by
  rw [cast_width hp, Int.mul_add (2*(p:Int)),Int.mul_one,
    Int.mul_left_comm (2*(p:Int)) 2]
  omega

private theorem cost_dichotomy {t q r a b : Int} (ht : 1 ≤ t)
    (hab : t*a+b=t*q+r) : q+r ≤ (a.natAbs:Int)+b.natAbs ∨
      q+1+t-r ≤ (a.natAbs:Int)+b.natAbs := by
  have aa := Int.le_natAbs (a := a)
  have bb := Int.le_natAbs (a := b)
  by_cases left : a ≤ q
  · apply Or.inl
    have scale := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ q-a by omega)
    rw [Int.one_mul,Int.mul_sub] at scale
    omega
  · apply Or.inr
    have scale := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ a by omega) (show 0 ≤ t by omega)
    rw [Int.mul_add,Int.mul_one] at scale
    have negb := Int.le_natAbs (a := -b)
    rw [Int.natAbs_neg] at negb
    omega

private theorem beyond_three {p : Nat} (hp : 4 ≤ p) :
    (2*(p:Int))*((2*p-4:Nat):Int) < 3*(width p:Int) := by
  let t := 2*(p:Int)
  let u := (p:Int)-3
  have hs : ((2*p-4:Nat):Int) = 2*u+2 := by dsimp [u]; omega
  have hw : (width p:Int) = t*u+p+1 := cast_width hp
  have ht : 0 ≤ t := by dsimp [t]; omega
  have hu : 1 ≤ u := by dsimp [u]; omega
  have product := Int.mul_le_mul_of_nonneg_left hu ht
  rw [Int.mul_one] at product
  change t*_ < _
  rw [hs,hw,Int.mul_add t, Int.mul_left_comm t 2]
  dsimp [t] at *
  omega

theorem multiples_unreachable (p : Nat) (hp : 4 ≤ p) (x y : Int)
    (gap : y-x=(width p:Int) ∨ y-x=2*(width p:Int) ∨ 3*(width p:Int)≤y-x) :
    ¬ ReachWithin (2*(p:Int)) (2*p-4) x y := by
  rintro ⟨a,b,hab,hcost⟩
  have ht : 1 ≤ 2*(p:Int) := by omega
  rcases gap with h | h | h
  · have shape : (2*(p:Int))*a+b=(2*(p:Int))*((p:Int)-3)+(p+1) := by
      rw [cast_width hp] at h
      omega
    rcases cost_dichotomy ht shape with hc | hc <;> omega
  · have shape : (2*(p:Int))*a+b=(2*(p:Int))*(2*((p:Int)-3)+1)+2 := by
      rw [double_width hp] at h
      omega
    rcases cost_dichotomy ht shape with hc | hc <;> omega
  · have budget : (a.natAbs:Int)+b.natAbs ≤ ((2*p-4:Nat):Int) := by omega
    have reach := max_displacement (a := a) (b := b) ht
    have limit := Int.mul_le_mul_of_nonneg_left budget (show 0 ≤ 2*(p:Int) by omega)
    have beyond := beyond_three hp
    omega

theorem between_left_reachable (p : Nat) (hp : 4 ≤ p) (x y : Int)
    (h : y-x=2*(width p:Int)-2 ∨ y-x=2*(width p:Int)-1) :
    ReachWithin (2*(p:Int)) (2*p-4) x y := by
  let q := 2*((p:Int)-3)+1
  have hap : 0 ≤ q := by dsimp [q]; omega
  have absq := Int.natAbs_of_nonneg hap
  have wide : 2*(width p:Int)=(2*(p:Int))*q+2 := double_width hp
  rcases h with h | h
  · exact ⟨q,0,by omega,by dsimp only [q] at *; omega⟩
  · exact ⟨q,1,by omega,by dsimp only [q] at *; omega⟩

theorem middle_right_reachable (p : Nat) (hp : 4 ≤ p) (x y : Int)
    (h : y-x=(width p:Int)+1) : ReachWithin (2*(p:Int)) (2*p-4) x y := by
  let q := (p:Int)-3+1
  let rem := 2-(p:Int)
  have aq := Int.natAbs_of_nonneg (show 0 ≤ q by dsimp [q]; omega)
  have ar := Int.natAbs_of_nonneg (show 0 ≤ -rem by dsimp [rem]; omega)
  rw [Int.natAbs_neg] at ar
  refine ⟨q,rem,?_,?_⟩
  · rw [cast_width hp] at h
    dsimp only [q,rem]
    rw [Int.mul_add,Int.mul_one]
    omega
  · dsimp only [q,rem] at *; omega

def Separated (p : Nat) (marked : Int → Prop) : Prop :=
  ∀ x y, x<y → marked x → marked y → ¬ ReachWithin (2*(p:Int)) (2*p-4) x y

private theorem point_gap {p : Nat} (hp : 4 ≤ p) {x y : Int} (lt : x<y)
    (avoid : ¬ ReachWithin (2*(p:Int)) (2*p-4) x y) :
    (width p:Int)-1 ≤ y-x := by
  have h : (width p:Int)-1 = (period p (2*p-4):Int) := by simp [width]
  rw [h]
  by_cases good : (period p (2*p-4):Int) ≤ y-x
  · exact good
  · exact False.elim (avoid (reach_short_of_radius p _ (by omega) (by omega) x y lt (by omega)))

theorem three_point_span {p : Nat} (hp : 4 ≤ p) {marked : Int → Prop}
    (packing : Separated p marked) {x y z : Int} (xy : x<y) (yz : y<z)
    (hx : marked x) (hy : marked y) (hz : marked z) : 2*(width p:Int) ≤ z-x := by
  have left := point_gap hp xy (packing x y xy hx hy)
  have right := point_gap hp yz (packing y z yz hy hz)
  by_cases span : 2*(width p:Int) ≤ z-x
  · exact span
  · exact False.elim (packing x z (by omega) hx hz (between_left_reachable p hp x z (by omega)))

theorem tight_three_point {p : Nat} (hp : 4 ≤ p) {marked : Int → Prop}
    (packing : Separated p marked) {x y z : Int} (xy : x<y) (yz : y<z)
    (hx : marked x) (hy : marked y) (hz : marked z) (span : z-x=2*(width p:Int)) :
    y-x=(width p:Int) ∧ z-y=(width p:Int) := by
  have left := point_gap hp xy (packing x y xy hx hy)
  have right := point_gap hp yz (packing y z yz hy hz)
  have forbidLeft : y-x ≠ (width p:Int)+1 := fun eq =>
    packing x y xy hx hy (middle_right_reachable p hp x y eq)
  have forbidRight : z-y ≠ (width p:Int)+1 := fun eq =>
    packing y z yz hy hz (middle_right_reachable p hp y z eq)
  omega

def Coloring (p colors : Nat) (f : Int → Nat) : Prop :=
  (∀ x, f x < colors) ∧ ∀ x y, x<y → f x=f y → ¬ ReachWithin (2*(p:Int)) (2*p-4) x y

private theorem monochromatic {p colors : Nat} {f : Int → Nat} (proper : Coloring p colors f)
    (j : Nat) : Separated p (fun x => f x=j) :=
  fun x y lt hx hy => proper.2 x y lt (hx.trans hy.symm)

private def total (weight : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total weight n + weight n

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_indicator (value n : Nat) :
    total (fun j => if value=j then 1 else 0) n = if value<n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; split <;> split <;> split <;> omega

private theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [total,Nat.add_zero] using ih

private theorem total_bound {weight : Nat → Nat} {n : Nat} (cap : ∀ j, j<n → weight j≤2) :
    total weight n ≤ 2*n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have earlier := ih (fun j hj => cap j (by omega))
    have last := cap n (by omega)
    change total weight n + weight n ≤ _
    omega

private theorem saturated {weight : Nat → Nat} {n : Nat} (cap : ∀ j, j<n → weight j≤2)
    (full : total weight n=2*n) : ∀ j, j<n → weight j=2 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have earlier := total_bound (n := n) (fun j hj => cap j (by omega))
    have last := cap n (by omega)
    change total weight n + weight n=_ at full
    by_cases eq : j=n
    · rw [eq]; omega
    · exact ih (fun j hj => cap j (by omega)) (by omega) j (by omega)

def count (f : Int → Nat) (color : Nat) (start : Int) (len : Nat) : Nat :=
  total (fun i => if f (start+(i:Int))=color then 1 else 0) len

private theorem count_succ (f : Int → Nat) (j : Nat) (x : Int) (n : Nat) :
    count f j x (n+1) = count f j x n + if f (x+(n:Int))=j then 1 else 0 := rfl

private theorem all_counts (f : Int → Nat) (k : Nat) (bounded : ∀ x, f x<k) (x : Int) (n : Nat) :
    total (fun j => count f j x n) k=n := by
  induction n with
  | zero => exact total_zero k
  | succ n ih => simp only [count_succ,total_add,total_indicator,if_pos (bounded _),ih]

private theorem count_absent (f : Int → Nat) (j : Nat) (x : Int) (n : Nat)
    (absent : ∀ i : Nat, i<n → f (x+(i:Int))≠j) : count f j x n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ,ih (fun i hi => absent i (by omega)),if_neg (absent n (by omega))]

private theorem count_one (f : Int → Nat) (j : Nat) (x : Int) (n : Nat)
    (alone : ∀ a b : Nat, a<b → b<n → f (x+(a:Int))=j → f (x+(b:Int))≠j) :
    count f j x n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [count_succ]
    by_cases last : f (x+(n:Int))=j
    · rw [if_pos last,count_absent f j x n (fun i hi eq => alone i n hi (by omega) eq last)]; decide
    · rw [if_neg last,Nat.add_zero]; exact ih (fun a b ab bn => alone a b ab (by omega))

private theorem count_two (f : Int → Nat) (j : Nat) (x : Int) (n : Nat)
    (triple : ∀ a b c : Nat, a<b → b<c → c<n →
      f (x+(a:Int))=j → f (x+(b:Int))=j → f (x+(c:Int))≠j) : count f j x n ≤ 2 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [count_succ]
    by_cases last : f (x+(n:Int))=j
    · rw [if_pos last]
      have one := count_one f j x n (fun a b ab bn ha hb => triple a b n ab bn (by omega) ha hb last)
      omega
    · rw [if_neg last,Nat.add_zero]
      exact ih (fun a b c ab bc cn => triple a b c ab bc (by omega))

theorem window_bound {p colors : Nat} (hp : 4 ≤ p) {f : Int → Nat} (proper : Coloring p colors f)
    (j : Nat) (x : Int) : count f j x (2*width p) ≤ 2 := by
  apply count_two
  intro a b c ab bc cn ha hb hc
  have span := three_point_span hp (monochromatic proper j) (x := x+(a:Int)) (y := x+(b:Int))
    (z := x+(c:Int)) (by omega) (by omega) ha hb hc
  omega

private theorem congruent_gap {x y w : Int} (hw : 0<w) (xy : x<y) (residues : x%w=y%w) :
    y-x=w ∨ y-x=2*w ∨ 3*w≤y-x := by
  let k := y/w-x/w
  have diff : y-x=w*k := by
    dsimp only [k]
    rw [Int.mul_sub]
    have left := Int.emod_add_ediv x w
    have right := Int.emod_add_ediv y w
    omega
  have pos : 0<k := by
    by_cases positive : 0<k
    · exact positive
    · have bad := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega) (show 0≤w by omega)
      rw [Int.mul_zero] at bad
      omega
  by_cases one : k=1
  · left; simpa only [one,Int.mul_one] using diff
  · by_cases two : k=2
    · right; left; simpa only [two,Int.mul_comm w 2] using diff
    · right; right
      have high := Int.mul_le_mul_of_nonneg_left (show 3≤k by omega) (show 0≤w by omega)
      rw [Int.mul_comm w 3] at high
      omega

def residueColor (p : Nat) (x : Int) : Nat := (x%(width p:Int)).toNat

theorem residue_coloring (p : Nat) (hp : 4 ≤ p) : Coloring p (width p) (residueColor p) := by
  have positive : 0<(width p:Int) := by unfold width; omega
  have cast (x : Int) : (residueColor p x:Int)=x%(width p:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  constructor
  · intro x
    have := Int.emod_lt_of_pos x positive
    have := cast x
    omega
  · intro x y xy same
    have equal := (cast x).symm.trans ((congrArg (fun a : Nat => (a:Int)) same).trans (cast y))
    exact multiples_unreachable p hp x y (congruent_gap positive xy equal)

theorem power_chromatic (p colors : Nat) (hp : 4 ≤ p) :
    (∃ f, Coloring p colors f) ↔ width p ≤ colors := by
  constructor
  · rintro ⟨f,proper⟩
    have bound := total_bound (weight := fun j => count f j 0 (2*width p)) (n := colors)
      (fun j _ => window_bound hp proper j 0)
    rw [all_counts f colors proper.1 0 (2*width p)] at bound
    omega
  · intro enough
    have proper := residue_coloring p hp
    exact ⟨residueColor p,(fun x => Nat.lt_of_lt_of_le (proper.1 x) enough),proper.2⟩

theorem optimal_window {p : Nat} (hp : 4 ≤ p) {f : Int → Nat} (proper : Coloring p (width p) f)
    (x : Int) (j : Nat) (hj : j<width p) : count f j x (2*width p)=2 := by
  exact saturated (weight := fun j => count f j x (2*width p)) (n := width p)
    (fun j _ => window_bound hp proper j x) (all_counts f _ proper.1 x _) j hj

private theorem count_shift (f : Int → Nat) (j : Nat) (x : Int) (n : Nat) :
    count f j x (n+1) = (if f x=j then 1 else 0)+count f j (x+1) n := by
  induction n with
  | zero => simp [count,total]
  | succ n ih =>
    rw [count_succ f j x (n+1),ih,count_succ f j (x+1) n]
    have eq : x+((n+1:Nat):Int)=x+1+(n:Int) := by omega
    rw [eq,Nat.add_assoc]

private theorem exists_occurrence (f : Int → Nat) (j : Nat) (x : Int) (n : Nat)
    (present : 0<count f j x n) : ∃ i : Nat, i<n ∧ f (x+(i:Int))=j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ present)
  | succ n ih =>
    rw [count_succ] at present
    by_cases last : f (x+(n:Int))=j
    · exact ⟨n,by omega,last⟩
    · rw [if_neg last,Nat.add_zero] at present
      obtain ⟨i,hi,h⟩ := ih present
      exact ⟨i,by omega,h⟩

theorem optimal_period {p : Nat} (hp : 4 ≤ p) {f : Int → Nat} (proper : Coloring p (width p) f)
    (x : Int) : f (x+(width p:Int))=f x := by
  let n := 2*width p
  have nPositive : 0<n := by dsimp [n,width]; omega
  have left : count f (f x) x n=2 := optimal_window hp proper x _ (proper.1 x)
  have right : count f (f x) (x+1) n=2 := optimal_window hp proper (x+1) _ (proper.1 x)
  have shifted := count_shift f (f x) x n
  rw [count_succ,left,right,if_pos rfl] at shifted
  have last : f (x+(n:Int))=f x := by
    by_cases eq : f (x+(n:Int))=f x
    · exact eq
    · rw [if_neg eq] at shifted; omega
  have sub := count_shift f (f x) x (n-1)
  have len : n-1+1=n := by omega
  rw [len,left,if_pos rfl] at sub
  obtain ⟨i,hi,hit⟩ := exists_occurrence f (f x) (x+1) (n-1) (by omega)
  have mid := tight_three_point hp (monochromatic proper (f x)) (x := x) (y := x+1+(i:Int))
    (z := x+(n:Int)) (by omega) (by omega) rfl hit last (by dsimp only [n]; omega)
  have eq : x+1+(i:Int)=x+(width p:Int) := by omega
  simpa only [eq] using hit

theorem optimal_distinct {p : Nat} (hp : 4 ≤ p) {f : Int → Nat} (proper : Coloring p (width p) f)
    {x y : Int} (xy : x<y) (near : y<x+(width p:Int)) : f x≠f y := by
  intro same
  have far := optimal_period hp proper x
  have span := three_point_span hp (monochromatic proper (f x)) (x := x) (y := y)
    (z := x+(width p:Int)) xy near rfl same.symm far
  omega

private theorem period_shift_nat {f : Int → Nat} {w : Int} (periodic : ∀ x, f (x+w)=f x)
    (x : Int) (n : Nat) : f (x+w*(n:Int))=f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.ofNat_succ,Int.mul_add,Int.mul_one,← Int.add_assoc,periodic,ih]

private theorem period_shift_int {f : Int → Nat} {w : Int} (periodic : ∀ x, f (x+w)=f x)
    (x k : Int) : f (x+w*k)=f x := by
  cases k with
  | ofNat n => exact period_shift_nat periodic x n
  | negSucc n =>
    have shift := period_shift_nat periodic (x+w*(Int.negSucc n)) (n+1)
    have inverse : x+w*(Int.negSucc n)+w*((n+1:Nat):Int)=x := by
      rw [Int.negSucc_eq,Int.mul_neg,Int.ofNat_succ]; omega
    rw [inverse] at shift
    exact shift.symm

theorem optimal_fibres {p : Nat} (hp : 4 ≤ p) {f : Int → Nat} (proper : Coloring p (width p) f)
    (x y : Int) : f x=f y ↔ x%(width p:Int)=y%(width p:Int) := by
  let w : Int := width p
  have pos : 0<w := by dsimp [w,width]; omega
  have reduce (v : Int) : f v=f (v%w) := by
    have shift := period_shift_int (optimal_period hp proper) (v%w) (v/w)
    change f (v%w+w*(v/w))=f (v%w) at shift
    rwa [Int.emod_add_ediv] at shift
  change f x=f y ↔ x%w=y%w
  rw [reduce x,reduce y]
  constructor
  · intro same
    have left := Int.emod_nonneg x (show w≠0 by omega)
    have right := Int.emod_nonneg y (show w≠0 by omega)
    have leftTop := Int.emod_lt_of_pos x pos
    have rightTop := Int.emod_lt_of_pos y pos
    by_cases xy : x%w<y%w
    · exact False.elim (optimal_distinct hp proper xy (by change y%w<x%w+w; omega) same)
    · by_cases yx : y%w<x%w
      · exact False.elim (optimal_distinct hp proper yx (by change x%w<y%w+w; omega) same.symm)
      · omega
  · exact congrArg f

def GraphPowerColoring (p colors : Nat) (f : Int → Nat) : Prop :=
  (∀ x, f x<colors) ∧ ∀ x y, x<y → f x=f y → ¬ ∃ n, n≤2*p-4 ∧ Walk (2*(p:Int)) x n y

theorem coloring_iff_walks (p colors : Nat) (f : Int → Nat) :
    Coloring p colors f ↔ GraphPowerColoring p colors f := by
  unfold Coloring GraphPowerColoring
  simp only [reach_iff_walk]

theorem graph_power_chromatic (p colors : Nat) (hp : 4 ≤ p) :
    (∃ f, GraphPowerColoring p colors f) ↔ p*(2*p-5)+1 ≤ colors := by
  simpa only [← coloring_iff_walks,width,period_sub p hp] using power_chromatic p colors hp

theorem graph_power_rigidity (p : Nat) (hp : 4 ≤ p) (f : Int → Nat)
    (proper : GraphPowerColoring p (p*(2*p-5)+1) f) (x y : Int) :
    f x=f y ↔ x%((p*(2*p-5)+1:Nat):Int)=y%((p*(2*p-5)+1:Nat):Int) := by
  have widthEq : width p=p*(2*p-5)+1 := by rw [width,period_sub p hp]
  rw [← widthEq,← coloring_iff_walks] at proper
  rw [← widthEq]
  exact optimal_fibres hp proper x y

#print axioms graph_power_chromatic
#print axioms graph_power_rigidity

end NextGraph

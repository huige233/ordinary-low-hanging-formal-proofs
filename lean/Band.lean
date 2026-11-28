import Lean

namespace ShiftedPartitions

set_option maxHeartbeats 1400000

local macro "poly" : tactic => `(tactic|
  (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul, Int.mul_zero,
    Int.zero_mul, Int.reduceMul, Int.reduceAdd, Int.reduceSub] at * <;>
    simp only [← Int.mul_assoc] at * <;> omega))

def twiceSlack (n target used parts : Int) := used * (2*n+1-used) - 2*parts*target

private theorem within_run (n target used parts size count placed : Int)
    (place : 0 ≤ placed) (limit : placed ≤ count) (positive : 0 ≤ size)
    (left : 0 ≤ twiceSlack n target used parts)
    (right : 0 ≤ twiceSlack n target (used+size*count) (parts+count)) :
    0 ≤ twiceSlack n target (used+size*placed) (parts+placed) := by
  let slope := size*(2*n+1-2*used) - 2*target
  have square : 0 ≤ size*size := Int.mul_nonneg positive positive
  by_cases h : 0 ≤ slope - size*size*placed
  · have prod := Int.mul_nonneg place h
    dsimp [slope] at prod
    unfold twiceSlack at *
    poly
  · have extension := Int.mul_nonneg square (show 0 ≤ count by omega)
    have prod := Int.mul_nonneg (show 0 ≤ count-placed by omega)
      (show 0 ≤ size*size*(count+placed)-slope by rw [Int.mul_add]; omega)
    dsimp [slope] at prod
    unfold twiceSlack at *
    poly

private theorem pairEndpoint (n target pairs h : Int)
    (eqn : 2*pairs+target+h=2*n+1) (pe : 0 ≤ pairs) (hh : 0 ≤ h) :
    0 ≤ twiceSlack n target (2*pairs) pairs := by
  have form : 2*n+1-2*pairs = target+h := by omega
  unfold twiceSlack
  rw [form]
  have pos := Int.mul_nonneg pe hh
  poly

private theorem tripleEndpoint (n target pairs h gap : Int)
    (eqn : 2*pairs+target+h=2*n+1) (defgap : gap=3*n-2*target)
    (pe : 0 ≤ pairs) (hh : 4 ≤ h) (room : 6*gap+252 ≤ 4*pairs) :
    0 ≤ twiceSlack n target (2*pairs+18) (pairs+6) := by
  have form : 2*n+1-(2*pairs+18) = target+h-18 := by omega
  have extra := Int.mul_nonneg pe (show 0 ≤ h-4 by omega)
  unfold twiceSlack
  rw [form]
  poly

private theorem sixEndpoint (n k target sevens : Int)
    (total : n*(n+1)=2*k*target) (last : 49*sevens+7 ≤ 2*target)
    (vpos : 0 ≤ sevens) : 0 ≤ twiceSlack n target (n-7*sevens) (k-sevens) := by
  have pos := Int.mul_nonneg vpos (show 0 ≤ 2*target-49*sevens-7 by omega)
  unfold twiceSlack
  poly

private theorem fullEndpoint (n k target : Int) (total : n*(n+1)=2*k*target) :
    0 ≤ twiceSlack n target n k := by unfold twiceSlack; poly

def profile (pairs sixes sevens : Nat) : List Nat :=
  List.replicate pairs 2 ++ (List.replicate 6 3 ++
    (List.replicate sixes 6 ++ List.replicate sevens 7))

def Slack (n target : Nat) (sizes : List Nat) : Prop :=
  ∀ j, j ≤ sizes.length →
    0 ≤ twiceSlack n target (Nat.sum (sizes.take j)) j

private theorem sum_append (left right : List Nat) :
    Nat.sum (left ++ right) = Nat.sum left + Nat.sum right := by
  induction left with
  | nil => simp
  | cons x rest ih => simp [ih, Nat.add_assoc]

private theorem sum_replicate (length size : Nat) :
    Nat.sum (List.replicate length size) = length*size := by
  induction length with
  | zero => simp
  | succ length ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem profile_length (e r v : Nat) : (profile e r v).length = e+6+r+v := by
  simp [profile]; omega

theorem profile_sum (e r v : Nat) : Nat.sum (profile e r v) = 2*e+18+6*r+7*v := by
  simp [profile, sum_append, sum_replicate]; omega

theorem profile_ascending (e r v : Nat) : (profile e r v).Pairwise (· ≤ ·) := by
  simp [profile, List.pairwise_append, or_imp, and_imp]
  repeat' (first | apply And.intro | intro h)
  all_goals omega

theorem profile_sizes (e r v : Nat) : ∀ x ∈ profile e r v, x=2 ∨ x=3 ∨ x=6 ∨ x=7 := by
  simp [profile, or_imp, and_imp]
  repeat' (first | apply And.intro | intro h)
  all_goals omega

private theorem prefix_sum (e r v j : Nat) : Nat.sum ((profile e r v).take j) =
    2*min j e+3*min (j-e) 6+6*min (j-e-6) r+7*min (j-e-6-r) v := by
  unfold profile
  simp only [List.take_append_eq_append_take, List.take_replicate, List.length_replicate,
    sum_append, sum_replicate]
  omega

theorem profile_slack (n k target e r v h gap : Nat)
    (len : e+6+r+v=k) (weight : 2*e+18+6*r+7*v=n)
    (eqn : 2*e+target+h=2*n+1) (defgap : gap+2*target=3*n)
    (hh : 4 ≤ h) (room : 6*gap+252 ≤ 4*e) (last : 49*v+7 ≤ 2*target)
    (total : n*(n+1)=2*k*target) : Slack n target (profile e r v) := by
  have ei : 2*(e:Int)+(target:Int)+(h:Int)=2*(n:Int)+1 := by omega
  have gi : (gap:Int)=3*(n:Int)-2*(target:Int) := by omega
  have ti : (n:Int)*((n:Int)+1)=2*(k:Int)*(target:Int) := by exact_mod_cast total
  have pair := pairEndpoint n target e h ei (by omega) (by omega)
  have triple := tripleEndpoint n target e h gap ei gi (by omega) (by omega) (by omega)
  have six := sixEndpoint n k target v ti (by omega) (by omega)
  have full := fullEndpoint n k target ti
  intro j hj
  rw [profile_length] at hj
  rw [prefix_sum]
  by_cases p : j ≤ e
  · have count : 2*min j e+3*min (j-e) 6+6*min (j-e-6) r+7*min (j-e-6-r) v = 2*j := by omega
    rw [count]
    have res := within_run n target 0 0 2 e j (by omega) (by omega) (by decide)
      (by simp [twiceSlack]) (by simpa using pair)
    simpa only [Int.zero_add, Int.ofNat_mul] using res
  by_cases t : j ≤ e+6
  · let b : Int := (j:Int)-e
    have count : (↑(2*min j e+3*min (j-e) 6+6*min (j-e-6) r+7*min (j-e-6-r) v):Int) =
        2*(e:Int)+3*b := by dsimp [b]; omega
    have jeq : (j:Int)=(e:Int)+b := by dsimp [b]; omega
    rw [count,jeq]
    exact within_run n target (2*e) e 3 6 b (by dsimp [b]; omega) (by dsimp [b]; omega)
      (by decide) pair (by simpa using triple)
  by_cases s : j ≤ e+6+r
  · let b : Int := (j:Int)-e-6
    have count : (↑(2*min j e+3*min (j-e) 6+6*min (j-e-6) r+7*min (j-e-6-r) v):Int) =
        (2*(e:Int)+18)+6*b := by dsimp [b]; omega
    have jeq : (j:Int)=((e:Int)+6)+b := by dsimp [b]; omega
    rw [count,jeq]
    apply within_run n target (2*e+18) (e+6) 6 r b (by dsimp [b]; omega)
      (by dsimp [b]; omega) (by decide) triple
    rw [show 2*(e:Int)+18+6*(r:Int)=(n:Int)-7*(v:Int) by omega,
      show (e:Int)+6+r=(k:Int)-v by omega]
    exact six
  · let b : Int := (j:Int)-e-6-r
    have count : (↑(2*min j e+3*min (j-e) 6+6*min (j-e-6) r+7*min (j-e-6-r) v):Int) =
        ((n:Int)-7*(v:Int))+7*b := by dsimp [b]; omega
    have jeq : (j:Int)=((k:Int)-v)+b := by dsimp [b]; omega
    rw [count,jeq]
    apply within_run n target ((n:Int)-7*v) ((k:Int)-v) 7 v b (by dsimp [b]; omega)
      (by dsimp [b]; omega) (by decide) six
    rw [show (n:Int)-7*(v:Int)+7*v=n by omega, show (k:Int)-v+v=k by omega]
    exact full

def labels : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: labels n

inductive Reorders : List Nat → List Nat → Prop
  | nil : Reorders [] []
  | keep (x : Nat) {left right} : Reorders left right → Reorders (x::left) (x::right)
  | swap (x y : Nat) (tail : List Nat) : Reorders (x::y::tail) (y::x::tail)
  | trans {first second third} : Reorders first second → Reorders second third → Reorders first third

def Fits (n target : Nat) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | size::sizes, block::blocks => block.length = size ∧ Nat.sum block = target ∧
      (∀ x ∈ block, 1 ≤ x ∧ x ≤ n) ∧ Fits n target sizes blocks
  | _, _ => False

def Equitable (n target : Nat) (sizes : List Nat) : Prop :=
  ∃ blocks, Fits n target sizes blocks ∧ Reorders blocks.join (labels n)

private theorem count_reorder (predicate : Nat → Bool) {left right} (h : Reorders left right) :
    left.countP predicate = right.countP predicate := by
  induction h with
  | nil => rfl
  | keep x _ ih => simp [List.countP_cons, ih]
  | swap x y tail => simp only [List.countP_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem count_labels (c n : Nat) (positive : 0 < c) :
    (labels n).countP (fun x => decide (c ≤ x)) = n+1-c := by
  induction n with
  | zero => simp [labels]; omega
  | succ n ih => by_cases h : c ≤ n+1 <;> simp [labels, List.countP_cons, ih, h] <;> omega

private theorem sum_bound (xs : List Nat) (cap : Nat) (h : ∀ x ∈ xs, x ≤ cap) :
    Nat.sum xs ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have head := h x (by simp)
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [Nat.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private def demand (size : Nat) := if size=2 then 2 else if size=3 then 1 else 0

private theorem block_count {size n target c : Nat} {block : List Nat} (cutoff : c+n=target)
    (triple : 3*(c-1)<target) (length : block.length=size) (total : Nat.sum block=target)
    (bounds : ∀ x ∈ block, 1≤x ∧ x≤n) :
    demand size ≤ block.countP (fun x => decide (c≤x)) := by
  by_cases two : size=2
  · rw [two] at length ⊢
    cases block with
    | nil => simp at length
    | cons x block =>
      cases block with
      | nil => simp at length
      | cons y block =>
        cases block with
        | cons z block => simp at length
        | nil =>
          have xle := (bounds x (by simp)).2
          have yle := (bounds y (by simp)).2
          simp at total
          have xc : c≤x := by omega
          have yc : c≤y := by omega
          simp [demand, List.countP_cons, xc, yc]
  · by_cases three : size=3
    · have existsHigh : 0 < block.countP (fun x => decide (c≤x)) := by
        apply Classical.byContradiction
        intro h
        have hb : ∀ x ∈ block, x ≤ c-1 := by
          intro x hx
          by_cases cx : c≤x
          · exact False.elim (h ((List.countP_pos _).mpr ⟨x,hx,by simp [cx]⟩))
          · omega
        have bound := sum_bound block (c-1) hb
        rw [length,three] at bound
        omega
      simpa [demand,two,three] using existsHigh
    · simp [demand,two,three]

private theorem blocks_count {n target c : Nat} (cutoff : c+n=target) (triple : 3*(c-1)<target)
    (sizes : List Nat) (blocks : List (List Nat)) (fit : Fits n target sizes blocks) :
    Nat.sum (sizes.map demand) ≤ blocks.join.countP (fun x => decide (c≤x)) := by
  induction sizes generalizing blocks with
  | nil => cases blocks <;> simp [Fits] at *
  | cons size sizes ih =>
    cases blocks with
    | nil => exact False.elim fit
    | cons block blocks =>
      obtain ⟨length,total,bounds,tail⟩ := fit
      have first := block_count cutoff triple length total bounds
      have rest := ih blocks tail
      simp only [List.map_cons, Nat.sum_cons, List.join, List.countP_append]
      omega

theorem profile_unsolvable (n target e r v h : Nat)
    (eqn : 2*e+target+h=2*n+1) (hh : h≤5) (lo : n<target) (hi : 2*target≤3*n) :
    ¬ Equitable n target (profile e r v) := by
  rintro ⟨blocks,fit,reorder⟩
  let c := target-n
  have cutoff : c+n=target := by dsimp [c]; omega
  have pos : 0<c := by omega
  have triple : 3*(c-1)<target := by omega
  have count := blocks_count cutoff triple _ _ fit
  rw [count_reorder _ reorder, count_labels _ _ pos] at count
  simp [profile, List.map_append, sum_append, sum_replicate, demand] at count
  omega

private theorem scaled_gap (n k target u : Int) (kp : 0<k) (up : 0≤u)
    (nlo : 2*k≤n) (nhi : n≤3*k) (eqn : n+1+u=3*k) (total : n*(n+1)=2*k*target) :
    2*u ≤ 3*n-2*target ∧ 3*n-2*target ≤ 3*u := by
  have multiply := congrArg (fun z : Int => n*z) eqn
  dsimp only at multiply
  have bridge : k*(3*n-2*target)=n*u := by poly
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=k) _ kp
    have prod := Int.mul_nonneg (show 0≤n-2*k by omega) up
    poly
  · apply Int.le_of_mul_le_mul_left (a:=k) _ kp
    have prod := Int.mul_nonneg (show 0≤3*k-n by omega) up
    poly

def pairs (n target : Nat) := (2*n+1-target-4)/2

def sevens (n k e : Nat) := n+4*e+18-6*k

def sixes (k e v : Nat) := k-e-6-v

def counterexample (n k target : Nat) :=
  let e := pairs n target
  let v := sevens n k e
  profile e (sixes k e v) v

def ValidCounterexample (n k target : Nat) (sizes : List Nat) : Prop :=
  0<k ∧ 0<n ∧ n*(n+1)=2*k*target ∧ sizes.length=k ∧ Nat.sum sizes=n ∧
  sizes.Pairwise (·≤·) ∧ (∀ x ∈ sizes, x=2 ∨ x=3 ∨ x=6 ∨ x=7) ∧
  Slack n target sizes ∧ ¬ Equitable n target sizes

theorem shifted_band (n k target : Nat) (large : 1000≤k) (lower : 29*k≤10*(n+1))
    (upper : n+1≤3*k) (total : n*(n+1)=2*k*target) :
    ValidCounterexample n k target (counterexample n k target) := by
  let u := 3*k-(n+1)
  have un : n+1+u=3*k := by dsimp [u]; omega
  have ui : (n:Int)+1+(u:Int)=3*(k:Int) := by omega
  have ti : (n:Int)*((n:Int)+1)=2*(k:Int)*(target:Int) := by exact_mod_cast total
  have band := scaled_gap n k target u (by omega) (by omega) (by omega) (by omega) ui ti
  let gap := 3*n-2*target
  have g1 : gap+2*target=3*n := by dsimp [gap]; omega
  have g2 : 2*u≤gap ∧ gap≤3*u := by omega
  let e := pairs n target
  let h := 2*n+1-target-2*e
  have hband : 4≤h ∧ h≤5 := by dsimp [h,e,pairs]; omega
  have eqn : 2*e+target+h=2*n+1 := by dsimp [h]; omega
  let v := sevens n k e
  have vs : 6*k+v=n+4*e+18 := by dsimp [v,sevens]; omega
  let r := sixes k e v
  have count : e+6+r+v=k := by dsimp [r,sixes]; omega
  have weight : 2*e+18+6*r+7*v=n := by omega
  change ValidCounterexample n k target (profile e r v)
  refine ⟨by omega,by omega,total,(profile_length _ _ _).trans count,
    (profile_sum _ _ _).trans weight,profile_ascending _ _ _,profile_sizes _ _ _,?_,?_⟩
  · exact profile_slack n k target e r v h gap count weight eqn g1 hband.1
      (by omega) (by omega) total
  · exact profile_unsolvable n target e r v h eqn hband.2 (by omega) (by omega)

#print axioms shifted_band

private theorem int_bezout (a b : Nat) :
    ∃ x y : Int, (a:Int)*x+(b:Int)*y=(Nat.gcd a b:Int) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨left,right,prev⟩ := ih
    refine ⟨right-(↑(b/a):Int)*left,left,?_⟩
    rw [Nat.gcd_rec a b]
    have division : (↑(b%a):Int)+(a:Int)*(↑(b/a):Int)=(b:Int) := by
      exact_mod_cast Nat.mod_add_div b a
    have mul := congrArg (fun z : Int => z*left) division
    dsimp only at mul
    poly

private theorem nat_inverse_witness (a b : Nat) (apos : 0<a) (bpos : 0<b)
    (coprime : Nat.gcd a b=1) : ∃ x y : Nat, a*x=b*y+1 := by
  obtain ⟨left,right,eqn⟩ := int_bezout a b
  rw [coprime] at eqn
  let pad : Int := (left.natAbs:Int)+(right.natAbs:Int)+1
  have xp : -left≤pad := by
    have ub := Int.le_natAbs (a := -left)
    rw [Int.natAbs_neg] at ub
    dsimp [pad]; omega
  have yp : right≤pad := by have bound := Int.le_natAbs (a := right); dsimp [pad]; omega
  have pp : 0≤pad := by dsimp [pad]; omega
  have padA : pad≤(a:Int)*pad := by
    have extra := Int.mul_nonneg (show 0≤(a:Int)-1 by omega) pp
    rw [Int.sub_mul,Int.one_mul] at extra
    omega
  have padB : pad≤(b:Int)*pad := by
    have extra := Int.mul_nonneg (show 0≤(b:Int)-1 by omega) pp
    rw [Int.sub_mul,Int.one_mul] at extra
    omega
  let x := left+(b:Int)*pad
  let y := (a:Int)*pad-right
  refine ⟨x.toNat,y.toNat,?_⟩
  have hxi : (↑(x.toNat):Int)=x := Int.toNat_of_nonneg (by dsimp [x]; omega)
  have hyi : (↑(y.toNat):Int)=y := Int.toNat_of_nonneg (by dsimp [y]; omega)
  have res : (a:Int)*(↑(x.toNat):Int)=(b:Int)*(↑(y.toNat):Int)+1 := by
    rw [hxi,hyi]
    dsimp [x,y]
    poly
  exact_mod_cast res

local macro "npoly" : tactic => `(tactic|
  (simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
    Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd] at * <;>
    simp only [← Nat.mul_assoc] at * <;> omega))

private theorem twice_triangle (a : Nat) : ∃ t : Nat, 2*t=a*(a+1) := by
  induction a with
  | zero => exact ⟨0,rfl⟩
  | succ a ih =>
    obtain ⟨t,eqn⟩ := ih
    refine ⟨t+a+1,?_⟩
    change 2*(t+a+1)=(a+1)*(a+1+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega

theorem all_rational_slopes (a b : Nat) (bpos : 0<b) (coprime : Nat.gcd a b=1)
    (lower : 29*b≤10*a) (upper : a≤3*b) (bound : Nat) :
    ∃ n k target : Nat, bound<k ∧ b*(n+1)=a*k ∧
      ValidCounterexample n k target (counterexample n k target) := by
  have apos : 0<a := by omega
  obtain ⟨x,y,inverse⟩ := nat_inverse_witness a b apos bpos coprime
  obtain ⟨triangle,twice⟩ := twice_triangle a
  let offset := bound+1001
  let m := x+b*y+2*(b*offset)
  let q := (a+1)*y+2*(a*offset)
  let n := b*q
  let k := b*m
  let target := triangle*y+a*a*offset
  have nform : n+1=a*m := by dsimp [n,q,m]; npoly
  have sumform : 2*target=a*q := by
    have lifted := congrArg (fun z => z*y) twice
    dsimp [target,q] at *
    npoly
  have total : n*(n+1)=2*k*target := by
    rw [nform]
    change (b*q)*(a*m)=2*(b*m)*target
    calc
      _ = (b*m)*(a*q) := by ac_rfl
      _ = (b*m)*(2*target) := by rw [sumform]
      _ = _ := by ac_rfl
  have grow1 := Nat.le_mul_of_pos_left offset bpos
  have grow2 := Nat.le_mul_of_pos_left m bpos
  have big : bound<k ∧ 1000≤k := by dsimp [k,m,offset] at *; omega
  have low : 29*k≤10*(n+1) := by
    rw [nform]
    have scaled := Nat.mul_le_mul_right m lower
    simpa only [k,Nat.mul_assoc] using scaled
  have high : n+1≤3*k := by
    rw [nform]
    have scaled := Nat.mul_le_mul_right m upper
    simpa only [k,Nat.mul_assoc] using scaled
  refine ⟨n,k,target,big.1,?_,shifted_band n k target big.2 low high total⟩
  rw [nform]
  dsimp [k]
  ac_rfl

#print axioms all_rational_slopes

end ShiftedPartitions

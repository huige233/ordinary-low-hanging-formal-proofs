import Lean

namespace GeneralPacking

def period (p s : Nat) : Nat := 2*p*(s+1-p)+p

def SingleStep (step x y : Int) : Prop :=
  y-x = 1 ∨ y-x = -1 ∨ y-x = step ∨ y-x = -step

inductive Walk (step x : Int) : Nat → Int → Prop where
  | nil : Walk step x 0 x
  | next {n : Nat} {u v : Int} : Walk step x n u → SingleStep step u v → Walk step x (n+1) v

def ReachWithin (step : Int) (s : Nat) (x y : Int) : Prop :=
  ∃ a b : Int, y-x = step*a+b ∧ a.natAbs+b.natAbs ≤ s

private theorem repeatStep {t x y : Int} {n : Nat} (walk : Walk t x n y) (delta : Int)
    (hd : delta = 1 ∨ delta = -1 ∨ delta = t ∨ delta = -t) (count : Nat) :
    Walk t x (n+count) (y+(count:Int)*delta) := by
  induction count with
  | zero => simpa using walk
  | succ count ih =>
    apply Walk.next ih
    unfold SingleStep
    rw [Int.ofNat_succ, Int.add_mul, Int.one_mul]
    omega

private theorem signedSteps {t x y : Int} {n : Nat} (walk : Walk t x n y) (delta amount : Int)
    (hd : delta = 1 ∨ delta = t) : Walk t x (n+amount.natAbs) (y+amount*delta) := by
  cases amount with
  | ofNat count => exact repeatStep walk delta (by omega) count
  | negSucc count =>
    have back := repeatStep walk (-delta) (by omega) (count+1)
    simpa only [Int.natAbs_negSucc, Int.negSucc_eq, Int.ofNat_succ, Int.neg_mul,
      Int.mul_neg] using back

private theorem walk_reach {t x y : Int} {n : Nat} (walk : Walk t x n y) :
    ReachWithin t n x y := by
  induction walk with
  | nil => exact ⟨0, 0, by simp, by decide⟩
  | @next n u v _ hedge ih =>
    obtain ⟨a,b,hab,hcost⟩ := ih
    rcases hedge with h | h | h | h
    · exact ⟨a,b+1,by omega,by have := Int.natAbs_add_le b 1; omega⟩
    · exact ⟨a,b+ -1,by omega,by have := Int.natAbs_add_le b (-1); omega⟩
    · exact ⟨a+1,b,by rw [Int.mul_add,Int.mul_one]; omega,
        by have := Int.natAbs_add_le a 1; omega⟩
    · exact ⟨a-1,b,by rw [Int.mul_sub,Int.mul_one]; omega,
        by have := Int.natAbs_add_le a (-1); omega⟩

theorem reach_iff_walk {t x y : Int} {s : Nat} :
    ReachWithin t s x y ↔ ∃ n, n ≤ s ∧ Walk t x n y := by
  constructor
  · rintro ⟨a,b,hab,hcost⟩
    refine ⟨a.natAbs+b.natAbs,hcost,?_⟩
    have jump := signedSteps (Walk.nil (step := t) (x := x)) t a (Or.inr rfl)
    have unit := signedSteps jump 1 b (Or.inl rfl)
    rw [Nat.zero_add, Int.mul_one, Int.mul_comm a t] at unit
    have heq : x+t*a+b=y := by omega
    rwa [heq] at unit
  · rintro ⟨n,hns,walk⟩
    obtain ⟨a,b,hab,hcost⟩ := walk_reach walk
    exact ⟨a,b,hab,Nat.le_trans hcost hns⟩

private theorem short_displacement {p u d : Int} (hp : 1 ≤ p)
    (hd : 0 < d) (hlt : d < (2*p)*u+p) :
    ∃ a b : Int, d = (2*p)*a+b ∧ (a.natAbs:Int)+b.natAbs ≤ u+p-1 := by
  let t := 2*p
  let q := d/t
  let r := d%t
  have ht : 0 < t := by dsimp [t]; omega
  have hq : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrt : r < t := Int.emod_lt_of_pos _ ht
  have split : r+t*q = d := Int.emod_add_ediv _ _
  change d < t*u+p at hlt
  have qu : q ≤ u := by
    by_cases above : q ≤ u
    · exact above
    have mul := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ q by omega) (show 0 ≤ t by omega)
    rw [Int.mul_add,Int.mul_one] at mul
    dsimp [t] at *
    omega
  have edge (eq : q=u) : r < p := by rw [eq] at split; omega
  by_cases small : r ≤ p
  · refine ⟨q,r,by change d=t*q+r; omega,?_⟩
    have abq := Int.eq_natAbs_of_zero_le hq
    have abr := Int.eq_natAbs_of_zero_le hr
    by_cases eq : q=u
    · have := edge eq; omega
    · omega
  · refine ⟨q+1,r-t,?_,?_⟩
    · change d=t*(q+1)+(r-t)
      rw [Int.mul_add,Int.mul_one]; omega
    · have abq := Int.eq_natAbs_of_zero_le (show 0 ≤ q+1 by omega)
      have abr := Int.eq_natAbs_of_zero_le (show 0 ≤ -(r-t) by omega)
      rw [Int.natAbs_neg] at abr
      have qlt : q < u := by
        by_cases eq : q=u
        · have := edge eq; omega
        · omega
      dsimp [t] at *
      omega

private theorem one_period_cost {p u a b : Int} (hp : 1 ≤ p)
    (shift : (2*p)*u+p = (2*p)*a+b) : u+p ≤ (a.natAbs:Int)+b.natAbs := by
  let t := 2*p
  change t*u+p=t*a+b at shift
  have ht : 1 ≤ t := by dsimp [t]; omega
  have aa := Int.le_natAbs (a := a)
  have bb := Int.le_natAbs (a := b)
  by_cases side : a ≤ u
  · have scaled := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ u-a by omega)
    rw [Int.one_mul,Int.mul_sub] at scaled
    omega
  · have scaled := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ a by omega) (show 0 ≤ t by omega)
    rw [Int.mul_add,Int.mul_one] at scaled
    have negb := Int.le_natAbs (a := -b)
    rw [Int.natAbs_neg] at negb
    dsimp [t] at *
    omega

theorem max_displacement {t a b : Int} (ht : 1 ≤ t) :
    t*a+b ≤ t*((a.natAbs:Int)+b.natAbs) := by
  have left := Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := a)) (show 0 ≤ t by omega)
  have right := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ (b.natAbs:Int) by omega)
  rw [Int.one_mul] at right
  rw [Int.mul_add]
  have := Int.le_natAbs (a := b)
  omega

private theorem cast_period (p s : Nat) : (period p s:Int) = (2*(p:Int))*(s+1-p:Nat)+(p:Int) := by
  simp [period,Int.ofNat_add,Int.ofNat_mul]

theorem reach_short_of_radius (p s : Nat) (hp : 1 ≤ p) (hs : p ≤ s+1) (x y : Int) (hxy : x<y)
    (hgap : y-x < (period p s:Int)) : ReachWithin (2*(p:Int)) s x y := by
  rw [cast_period] at hgap
  obtain ⟨a,b,hab,cost⟩ := short_displacement (p := (p:Int)) (u := ((s+1-p:Nat):Int))
    (by omega) (by omega) hgap
  exact ⟨a,b,hab,by omega⟩

theorem reach_short (p s : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) (x y : Int) (hxy : x<y)
    (hgap : y-x < (period p s:Int)) : ReachWithin (2*(p:Int)) s x y :=
  reach_short_of_radius p s hp (by omega) x y hxy hgap

theorem not_reach_period (p s : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) (x y : Int)
    (hgap : y-x = (period p s:Int) ∨ 2*(period p s:Int) ≤ y-x) :
    ¬ ReachWithin (2*(p:Int)) s x y := by
  rintro ⟨a,b,hab,hcost⟩
  rw [cast_period] at hgap
  let t := 2*(p:Int)
  let u : Int := (s+1-p:Nat)
  change y-x=t*a+b at hab
  change y-x=t*u+p ∨ 2*(t*u+p)≤y-x at hgap
  have ht : 1 ≤ t := by dsimp [t]; omega
  have cost : (a.natAbs:Int)+b.natAbs ≤ (s:Int) := by omega
  rcases hgap with h | h
  · have bound := one_period_cost (p := (p:Int)) (u := u) (a := a) (b := b) (by omega) (h.symm.trans hab)
    dsimp [u] at bound
    omega
  · have maxcost := max_displacement (a := a) (b := b) ht
    have costbound := Int.mul_le_mul_of_nonneg_left cost (show 0 ≤ t by omega)
    have domain : (s:Int) ≤ u+u := by dsimp [u]; omega
    have ceiling := Int.mul_le_mul_of_nonneg_left domain (show 0 ≤ t by omega)
    rw [Int.mul_add] at ceiling
    omega

end GeneralPacking

import EvenPacking.Geometry

namespace GeneralPacking

theorem boundary_reach_short (p : Nat) (hp : 2 ≤ p) (x y : Int) (hxy : x<y)
    (h : y-x < (period p (2*p-3):Int)) : ReachWithin (2*(p:Int)) (2*p-3) x y :=
  reach_short_of_radius p (2*p-3) (by omega) (by omega) x y hxy h

theorem boundary_not_reach (p : Nat) (hp : 2 ≤ p) (x y : Int)
    (hgap : y-x = ((period p (2*p-3)+1:Nat):Int) ∨
      2*((period p (2*p-3)+1:Nat):Int) ≤ y-x) : ¬ ReachWithin (2*(p:Int)) (2*p-3) x y := by
  rintro ⟨a,b,hab,hcost⟩
  let t := 2*(p:Int)
  let u : Int := (2*p-3+1-p:Nat)
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hr : ((2*p-3:Nat):Int)=u+u+1 := by dsimp [u]; omega
  have wu : ((period p (2*p-3)+1:Nat):Int)=t*u+p+1 := by
    simp [period,t,u,Int.ofNat_add,Int.ofNat_mul]
  have cost : (a.natAbs:Int)+b.natAbs ≤ ((2*p-3:Nat):Int) := by omega
  change y-x=t*a+b at hab
  rw [wu] at hgap
  rcases hgap with first | later
  · have aa := Int.le_natAbs (a := a)
    by_cases side : a ≤ u
    · have scaled := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ u-a by omega)
      rw [Int.one_mul,Int.mul_sub] at scaled
      have bb := Int.le_natAbs (a := b)
      dsimp only [u] at *
      omega
    · have scaled := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ a by omega) (show 0 ≤ t by omega)
      rw [Int.mul_add,Int.mul_one] at scaled
      have negb := Int.le_natAbs (a := -b)
      rw [Int.natAbs_neg] at negb
      dsimp only [u,t] at *
      omega
  · have maximum := max_displacement (a := a) (b := b) ht
    have bound := Int.mul_le_mul_of_nonneg_left cost (show 0 ≤ t by omega)
    rw [hr,Int.mul_add t (u+u) 1,Int.mul_one,Int.mul_add t u u] at bound
    dsimp only [t] at *
    omega

end GeneralPacking

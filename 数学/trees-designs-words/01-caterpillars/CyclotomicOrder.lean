import Census
import Cyclotomic

open scoped BigOperators Polynomial
open Polynomial

namespace FourSpine.Cyclotomic

private theorem short_power {r : ℕ} (pos : 0<r) (small : r<6) : ¬phi ∣ (-X : Poly)^r-1 := by
  interval_cases r
  · apply not_dvd_of_bezout (left := 1) (right := X) (number := 1) (by norm_num)
    rw [C_1]; unfold phi; ring
  · apply not_dvd_of_bezout (left := 2-X) (right := X-1) (number := 3) (by norm_num)
    norm_num only [map_ofNat]; unfold phi; ring
  · apply not_dvd_of_bezout (left := 1-X) (right := -1) (number := 2) (by norm_num)
    norm_num only [map_ofNat]; unfold phi; ring
  · apply not_dvd_of_bezout (left := X^3+X^2-2*X+1) (right := -X-2) (number := 3) (by norm_num)
    norm_num only [map_ofNat]; unfold phi; ring
  · apply not_dvd_of_bezout (left := -X^4+X^2-X) (right := -X-1) (number := 1) (by norm_num)
    rw [C_1]; unfold phi; ring

theorem six_dvd_of_difference {j : ℕ} (divides : phi ∣ first^j-second^j) : 6∣j := by
  have initial : phi ∣ first-(-X)*second := ⟨1+X^2, by unfold phi first second; ring⟩
  have powered := initial.trans (sub_dvd_pow_sub_pow first ((-X)*second) j)
  rw [mul_pow] at powered
  have productDvd : phi ∣ ((-X)^j-1)*second^j := by
    convert dvd_sub divides powered using 1
    ring
  have primitive := (phi_prime.dvd_or_dvd productDvd).resolve_right
    (fun h => coprime_second (phi_prime.dvd_of_dvd_pow h))
  have sixth : phi ∣ (-X : Poly)^6-1 := ⟨(X-1)*(X^3+1), by unfold phi; ring⟩
  have cycles : phi ∣ ((-X : Poly)^6)^(j/6)-1 := by
    simpa only [one_pow] using sixth.trans (sub_dvd_pow_sub_pow ((-X : Poly)^6) 1 (j/6))
  have expand : (-X : Poly)^j = (-X)^(j%6)*(((-X)^6)^(j/6)) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [expand] at primitive
  have reduce : phi ∣ (-X : Poly)^(j%6)-1 := by
    convert dvd_sub primitive (dvd_mul_of_dvd_right cycles ((-X : Poly)^(j%6))) using 1
    ring
  apply Nat.dvd_of_mod_eq_zero
  by_contra nonzero
  exact short_power (Nat.pos_of_ne_zero nonzero) (Nat.mod_lt _ (by decide)) reduce

private theorem sorted_obstruction {a b c d : ℕ} (order : d≤c) (balance : a+b=c+d) (strict : c<a)
    (divides : phi^3 ∣ alternating a b-alternating c d) : 6 ∣ a-b ∧ 6 ∣ c-d := by
  let up := a-c
  let across := c-b
  have hu : 0<up := by dsimp [up]; omega
  have hv : 0<across := by dsimp [across]; omega
  have fact := factorization b up across
  have aa : b+up+across=a := by dsimp [up,across]; omega
  have cc : b+across=c := by dsimp [across]; omega
  have dd : b+up=d := by dsimp [up]; omega
  rw [aa,cc,dd] at fact
  rw [fact] at divides
  have clean : ¬phi ∣ (X : Poly)^6*(first*second)^b := by
    intro divisor
    rcases phi_prime.dvd_or_dvd divisor with xdiv | pairdiv
    · exact coprime_X (phi_prime.dvd_of_dvd_pow xdiv)
    · exact (phi_prime.dvd_or_dvd (phi_prime.dvd_of_dvd_pow pairdiv)).elim coprime_first coprime_second
  have reduced := phi_prime.pow_dvd_of_dvd_mul_left 3 clean divides
  have upSix : 6∣up := by
    apply six_dvd_of_difference
    by_contra coprime
    exact difference_not_cube across hv (phi_prime.pow_dvd_of_dvd_mul_left 3 coprime reduced)
  have acrossSix : 6∣across := by
    apply six_dvd_of_difference
    by_contra coprime
    exact difference_not_cube up hu (phi_prime.pow_dvd_of_dvd_mul_right 3 coprime reduced)
  omega

def absoluteGap (l : Spine) : ℕ :=
  max (l.1+l.2.2.1) (l.2.1+l.2.2.2) - min (l.1+l.2.2.1) (l.2.1+l.2.2.2)

theorem three_leaf_alternative {a b : Spine} (ha : thick 3 a) (hb : thick 3 b)
    (same : ordinary a = ordinary b) :
    imbalance a ^ 2 = imbalance b ^ 2 ∨ (6∣absoluteGap a ∧ 6∣absoluteGap b) := by
  rcases a with ⟨a1,a2,a3,a4⟩
  rcases b with ⟨b1,b2,b3,b4⟩
  have one := congrArg (eval (1 : ℚ)) same
  simp only [Census.count_at_one] at one
  have powers : (3 : ℕ)^(a1+a2+a3+a4)=3^(b1+b2+b3+b4) := by
    exact_mod_cast (show (3:ℚ)^(a1+a2+a3+a4)=3^(b1+b2+b3+b4) by linarith)
  have balance := Nat.pow_right_injective (by decide : 2 ≤ 3) powers
  have left := mod_phi_power ha
  have right := mod_phi_power hb
  rw [same] at left
  have div := dvd_sub right left
  rw [sub_sub_sub_cancel_left] at div
  have sort (x y : ℕ) : alternating x y = alternating (max x y) (min x y) := by
    rcases le_total x y with h | h
    · simpa only [max_eq_right h,min_eq_left h] using alternating_comm x y
    · rw [max_eq_left h,min_eq_right h]
  dsimp only at div
  rw [sort (a1+a3) (a2+a4), sort (b1+b3) (b2+b4)] at div
  let aHigh := max (a1+a3) (a2+a4)
  let aLow := min (a1+a3) (a2+a4)
  let bHigh := max (b1+b3) (b2+b4)
  let bLow := min (b1+b3) (b2+b4)
  have sortA : aLow≤aHigh := by dsimp [aLow,aHigh]; omega
  have sortB : bLow≤bHigh := by dsimp [bLow,bHigh]; omega
  have sums : aHigh+aLow=bHigh+bLow := by dsimp [aHigh,aLow,bHigh,bLow]; omega
  rcases lt_trichotomy aHigh bHigh with less | equal | greater
  · right
    have back : phi^3 ∣ alternating bHigh bLow-alternating aHigh aLow := by
      obtain ⟨factor, hf⟩ := div
      exact ⟨-factor, by rw [mul_neg, ← hf, neg_sub]⟩
    exact (sorted_obstruction sortA sums.symm less back).symm
  · left
    have lows : aLow=bLow := by omega
    have natural : (a1+a3=b1+b3 ∧ a2+a4=b2+b4) ∨ (a1+a3=b2+b4 ∧ a2+a4=b1+b3) := by
      dsimp [aLow,aHigh,bLow,bHigh] at equal lows
      rcases le_total (a1+a3) (a2+a4) with ab | ab
      · rw [max_eq_right ab] at equal
        rw [min_eq_left ab] at lows
        rcases le_total (b1+b3) (b2+b4) with cd | cd
        · rw [max_eq_right cd] at equal
          rw [min_eq_left cd] at lows
          exact Or.inl ⟨lows,equal⟩
        · rw [max_eq_left cd] at equal
          rw [min_eq_right cd] at lows
          exact Or.inr ⟨lows,equal⟩
      · rw [max_eq_left ab] at equal
        rw [min_eq_right ab] at lows
        rcases le_total (b1+b3) (b2+b4) with cd | cd
        · rw [max_eq_right cd] at equal
          rw [min_eq_left cd] at lows
          exact Or.inr ⟨equal,lows⟩
        · rw [max_eq_left cd] at equal
          rw [min_eq_right cd] at lows
          exact Or.inl ⟨equal,lows⟩
    rcases natural with ⟨p,q⟩ | ⟨p,q⟩ <;>
      have hp := congrArg (fun n : ℕ => (n:ℚ)) p <;>
      have hq := congrArg (fun n : ℕ => (n:ℚ)) q <;>
      push_cast at hp hq <;> dsimp [imbalance] <;> nlinarith [hp,hq]
  · exact Or.inr (sorted_obstruction sortB sums greater div)

end FourSpine.Cyclotomic

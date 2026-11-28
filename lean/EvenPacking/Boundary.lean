import EvenPacking
import EvenPacking.BoundaryGeometry

namespace GeneralPacking

private theorem boundary_length (p : Nat) (hp : 2 ≤ p) :
    period p (2*p-3) = p*(2*p-3) := by
  unfold period
  have sub : 2*p-3+1-p = p-2 := by omega
  have double : 2*p-3 = (p-2)+(p-2)+1 := by omega
  rw [sub, double]
  simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]

private theorem boundary_mass (p : Nat) (hp : 2 ≤ p) :
    (2*p+1)*(p*(p-2))+2*p = p*(period p (2*p-3)) := by
  have double : 2*p-3 = (p-2)+(p-2)+1 := by omega
  have gap : (2*p+1)*(p-2)+2 = period p (2*p-3) := by
    rw [boundary_length p hp, double]
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  calc
    _ = p*((2*p+1)*(p-2)+2) := by
      rw [Nat.mul_add p ((2*p+1)*(p-2)) 2]
      ac_rfl
    _ = _ := congrArg (fun amount => p*amount) gap

private theorem boundary_high_count (p : Nat) (hp : 2 ≤ p) :
    period p (2*p-3) - p*(p-2) = p*(p-1) := by
  have pair : 2*p-3 = (p-2)+(p-1) := by omega
  rw [boundary_length p hp, pair, Nat.mul_add]
  omega

private theorem boundary_tile_length (p : Nat) (hp : 2 ≤ p) :
    (p-1)*(2*p-1) = period p (2*p-3)+1 := by
  have grow : 2*p-1 = (2*p-3)+2 := by omega
  have edge : (p-1)*(2*p-3)+(2*p-3) = p*(2*p-3) := by
    have addOne : (p-1)+1 = p := by omega
    simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * (2*p-3)) addOne
  rw [boundary_length p hp, grow, Nat.mul_add, Nat.mul_two]
  omega

private theorem boundary_tile_colors (p : Nat) (hp : 2 ≤ p) :
    (p-1)*(2*p-1) - (p-1)*(p-1) = p*(p-1) := by
  have pair : 2*p-1 = (p-1)+p := by omega
  rw [pair, Nat.mul_add, Nat.mul_comm (p-1) p]
  omega

theorem boundary_capacity (p colors : Nat) (hp : 2 ≤ p) :
    1+p*(p-1) ≤ colors ↔ (p+1)*period p (2*p-3) ≤ (2*p+1)*(colors-1) := by
  have positive : 0 < period p (2*p-3) := by unfold period; omega
  have cap := palette_capacity p (period p (2*p-3)) (p*(p-2)) (2*p) colors positive
    (by omega) (boundary_mass p hp)
  rwa [boundary_high_count p hp] at cap

private theorem boundary_upper (p colors : Nat) (hp : 2 ≤ p) (enough : 1+p*(p-1) ≤ colors) :
    ∃ f, IsColoring p (2*p-3) colors f := by
  let width := period p (2*p-3)+1
  let mask := blockPattern p 0 (p-1)
  have maskLength : mask.length = (p-1)*(2*p-1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using blockPattern_length p 0 (p-1) (by omega)
  have length : mask.length = width := maskLength.trans (boundary_tile_length p hp)
  have maskCount : mask.count true = (p-1)*(p-1) := by
    simpa only [Nat.mul_zero, Nat.zero_add] using blockPattern_count p 0 (p-1)
  have capacity : 1+(mask.length-mask.count true) ≤ colors := by
    rwa [maskLength, maskCount, boundary_tile_colors p hp]
  exact block_coloring p (2*p-3) colors width mask (by dsimp [width]; omega) length capacity
    (blockPattern_independent p 0 (p-1) (by omega)) (boundary_not_reach p hp)

theorem boundary_packing_exact (p colors : Nat) (hp : 2 ≤ p) :
    (∃ f, IsColoring p (2*p-3) colors f) ↔ 1+p*(p-1) ≤ colors := by
  constructor
  · rintro ⟨f,hf⟩
    exact (boundary_capacity p colors hp).mpr (coloring_lower_of_radius p (2*p-3) colors
      (by omega) (by omega) f hf)
  · exact boundary_upper p colors hp

theorem six_three_exact (colors : Nat) : (∃ f, IsColoring 3 3 colors f) ↔ 7 ≤ colors :=
  boundary_packing_exact 3 colors (by decide)

#print axioms boundary_packing_exact

end GeneralPacking

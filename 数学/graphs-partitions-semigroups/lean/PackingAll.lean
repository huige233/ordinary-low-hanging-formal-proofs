import EvenPacking.Boundary

namespace GeneralPacking

theorem all_even_packing_exact (p s colors : Nat) (hp : 1 ≤ p) (hs : 2*p-3 ≤ s) :
    (∃ f, IsColoring p s colors f) ↔ chromaticNumber p s ≤ colors := by
  by_cases interior : 2*p-2 ≤ s
  · exact even_packing_exact p s colors hp interior
  · have hp2 : 2 ≤ p := by omega
    have edge : s=2*p-3 := by omega
    rw [edge]
    exact (boundary_packing_exact p colors hp2).trans
      ((boundary_capacity p colors hp2).trans (round_threshold p (2*p-3) colors hp))

end GeneralPacking

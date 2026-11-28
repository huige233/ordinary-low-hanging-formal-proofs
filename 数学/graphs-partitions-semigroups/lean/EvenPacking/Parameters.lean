import Lean

namespace GeneralPacking

private theorem even_base (p : Nat) (hp : 1 ≤ p) :
    2*p*(p-1)+p = p*(2*p-1) := by
  have h : 2*p-1 = (p-1)+(p-1)+1 := by omega
  rw [h]
  simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]

private theorem raw_decomposition (p s : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) :
    ∃ a b : Nat, 2*p*(s+1-p)+p = a*(2*p+1)+b*(2*p-1) := by
  let k := (s-(2*p-2))/2
  have parity : s+1-p = (p-1)+2*k ∨ s+1-p = p+2*k := by
    dsimp [k]
    omega
  have step : 2*p*(2*k) = k*(2*p+1)+k*(2*p-1) := by
    have : (2*p+1)+(2*p-1) = 2*p+2*p := by omega
    rw [← Nat.mul_add, this, Nat.mul_add, Nat.mul_comm k (2*p), Nat.two_mul k, Nat.mul_add]
  rcases parity with even | odd
  · refine ⟨k, p+k, ?_⟩
    rw [even, Nat.mul_add, step, Nat.add_mul]
    have base := even_base p hp
    omega
  · refine ⟨p+k, k, ?_⟩
    rw [odd, Nat.mul_add, step, Nat.add_mul]
    have base : 2*p*p+p = p*(2*p+1) := by
      simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

theorem period_decomposition (p s : Nat) (hp : 1 ≤ p) (hs : 2*p-2 ≤ s) :
    ∃ A B : Nat, B < 2*p+1 ∧
      2*p*(s+1-p)+p = A*(2*p+1)+B*(2*p-1) ∧
      (2*p+1)*(p*A+(p-1)*B)+B = p*(2*p*(s+1-p)+p) := by
  obtain ⟨a,b,raw⟩ := raw_decomposition p s hp hs
  let g := 2*p+1
  let h := 2*p-1
  let q := b/g
  let r := b%g
  let A := a+q*h
  have hr : r < g := Nat.mod_lt b (by dsimp [g]; omega)
  have div : b = q*g+r := by
    simpa only [q, r, Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div b g).symm
  have length : 2*p*(s+1-p)+p = A*g+r*h := by
    calc
      _ = a*g+b*h := raw
      _ = a*g+(q*g+r)*h := congrArg (fun x => a*g+x*h) div
      _ = A*g+r*h := by
        dsimp only [A]
        rw [Nat.add_mul, Nat.add_mul]
        ac_rfl
  have coeff : g*(p-1)+1 = p*h := by
    dsimp only [g, h]
    rw [← even_base p hp, Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨A, r, hr, length, ?_⟩
  calc
    g*(p*A+(p-1)*r)+r = p*(A*g) + (g*(p-1))*r+r := by
      rw [Nat.mul_add]
      ac_rfl
    _ = p*(A*g)+(g*(p-1)+1)*r := by
      rw [Nat.add_mul (g*(p-1)) 1 r, Nat.one_mul, Nat.add_assoc]
    _ = p*(A*g)+(p*h)*r := by rw [coeff]
    _ = p*(A*g+r*h) := by rw [Nat.mul_add p (A*g) (r*h)]; ac_rfl
    _ = p*(2*p*(s+1-p)+p) := congrArg (fun size => p*size) length.symm

theorem palette_capacity (p width low remainder colors : Nat) (hw : 0 < width)
    (hr : remainder < 2*p+1) (mass : (2*p+1)*low+remainder = p*width) :
    1+(width-low) ≤ colors ↔ (p+1)*width ≤ (2*p+1)*(colors-1) := by
  let g := 2*p+1
  have low_le : low ≤ width := by
    apply Nat.le_of_mul_le_mul_left (c := g) _ (by dsimp [g]; omega)
    calc
      _ ≤ p*width := by dsimp [g]; omega
      _ ≤ g*width := Nat.mul_le_mul_right _ (by dsimp [g]; omega)
  have split : low+(width-low) = width := by omega
  have whole : g*width = p*width+(p+1)*width := by
    rw [← Nat.add_mul]
    apply congrArg (· * width)
    dsimp [g]
    omega
  have diff := congrArg (fun x => g*x) split
  change g*(low+(width-low)) = g*width at diff
  rw [Nat.mul_add, whole] at diff
  change g*low+remainder=p*width at mass
  change remainder < g at hr
  have count : g*(width-low) = (p+1)*width+remainder := by omega
  constructor
  · intro enough
    have mul := Nat.mul_le_mul_left g (show width-low ≤ colors-1 from by omega)
    rw [count] at mul
    change (p+1)*width ≤ g*(colors-1)
    omega
  · intro threshold
    change (p+1)*width ≤ g*(colors-1) at threshold
    have positive := Nat.mul_pos (Nat.zero_lt_succ p) hw
    have hc : 0 < colors := by
      cases colors with
      | zero =>
        have hv : (p+1)*width ≤ 0 := by simpa only [Nat.zero_sub, Nat.mul_zero] using threshold
        exact (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le positive hv)).elim
      | succ colors => omega
    apply Nat.le_of_not_gt
    intro insufficient
    have mul := Nat.mul_le_mul_left g (show (colors-1)+1 ≤ width-low from by omega)
    rw [Nat.mul_succ, count] at mul
    omega

#print axioms period_decomposition
#print axioms palette_capacity

end GeneralPacking

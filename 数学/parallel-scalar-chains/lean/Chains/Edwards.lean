import Std

namespace Chains.Edwards

open Lean.Grind

structure Extended (R : Type) where
  x : R
  y : R
  z : R
  t : R

variable {R : Type} [CommRing R]

def OnCurve (d : R) (p : Extended R) : Prop :=
  p.x * p.y = p.z * p.t ∧ p.y^2 - p.x^2 = p.z^2 + d*p.t^2

def negate (p : Extended R) : Extended R := ⟨-p.x, p.y, p.z, -p.t⟩

theorem negate_onCurve {d : R} {p : Extended R} (valid : OnCurve d p) : OnCurve d (negate p) := by
  obtain ⟨_, _⟩ := valid
  unfold OnCurve negate
  constructor <;> grind

def add (d : R) (p q : Extended R) : Extended R :=
  let minus := (p.y-p.x)*(q.y-q.x)
  let plus := (p.y+p.x)*(q.y+q.x)
  let twist := (2*d)*(p.t*q.t)
  let base := 2*(p.z*q.z)
  ⟨(plus-minus)*(base-twist), (base+twist)*(plus+minus),
    (base-twist)*(base+twist), (plus-minus)*(plus+minus)⟩

private def products (first second third fourth : R × R) : R × R × R × R :=
  (first.1*first.2, second.1*second.2, third.1*third.2, fourth.1*fourth.2)

def firstLayer (p q : Extended R) : R × R × R × R :=
  products (p.y-p.x,q.y-q.x) (p.y+p.x,q.y+q.x) (p.t,q.t) (p.z,q.z)

def lastLayer (d : R) (lanes : R × R × R × R) : Extended R :=
  let (minus,plus,twisted,base) := lanes
  let low := 2*base - (2*d)*twisted
  let high := 2*base + (2*d)*twisted
  let (x,y,z,t) := products (plus-minus,low) (high,plus+minus) (low,high) (plus-minus,plus+minus)
  ⟨x,y,z,t⟩

theorem two_layers (d : R) (p q : Extended R) :
    lastLayer d (firstLayer p q) = add d p q := rfl

theorem affine_fractions (d : R) (p q : Extended R) :
    let out := add d p q
    out.x * (p.z*q.z + d*p.t*q.t) = out.z * (p.x*q.y + p.y*q.x) ∧
    out.y * (p.z*q.z - d*p.t*q.t) = out.z * (p.y*q.y + p.x*q.x) ∧
    out.x*out.y = out.z*out.t := by
  dsimp [add]
  constructor
  · grind
  constructor <;> grind

theorem subtract_fractions (d : R) (p q : Extended R) :
    let out := add d p (negate q)
    out.x * (p.z*q.z - d*p.t*q.t) = out.z * (p.x*q.y - p.y*q.x) ∧
    out.y * (p.z*q.z + d*p.t*q.t) = out.z * (p.y*q.y - p.x*q.x) := by
  obtain ⟨hx, hy, _⟩ := affine_fractions d p (negate q)
  dsimp [negate] at hx hy ⊢
  constructor <;> grind

end Chains.Edwards

module

public import Mathlib.Data.Rat.Cast.Order

/-! # A closed signed-moment cover for the first floor-42 feedback estimate

The three coordinates are the third absolute moment, the signed second
moment, and the signed third moment. The checker can discard a cell if its
necessary moment inequalities fail, or if its remainder is too small to pay
the minimum compulsory defect. -/

@[expose] public section
namespace BerryEsseen.Floor42Moment

structure Box where
  l : ℚ
  u : ℚ
  b : ℚ
  B : ℚ
  g : ℚ
  G : ℚ
  deriving Inhabited

def Box.momentConditions (x : Box) : Prop :=
  let β := max 0 (max x.b (-x.B))
  let γ := max 0 (max x.g (-x.G))
  (1+β^2)^2 ≤ x.u^2*(1-β^2) ∧ (γ^2+2)^2 ≤ x.u^2*(γ^2+4) ∧
    max 0 (1+x.b)^3 ≤ max 0 (x.u+x.G)^2*max 0 (1-x.b) ∧
    max 0 (1-x.B)^3 ≤ max 0 (x.u-x.g)^2*max 0 (1+x.B) ∧
    0 < x.u+x.G ∧ 0 < x.u-x.g
instance (x : Box) : Decidable x.momentConditions := by unfold Box.momentConditions; infer_instance

def productUpper (l u b B : ℚ) : ℚ := max (max (l*b) (l*B)) (max (u*b) (u*B))
def Box.rbLo (x : Box) := min (x.l*x.b) (x.u*x.b)
def Box.rbHi (x : Box) := max (x.l*x.B) (x.u*x.B)
def Box.distance (x : Box) := max 0 (max (x.g-x.rbHi) (x.rbLo-x.G))

def Box.A (x : Box) (R : ℚ := 96/25) : ℚ :=
  max 0 ((3/2)*x.B+3*x.u^2/8)*(x.u+1) +
    3/2*productUpper x.b x.B x.g x.G + 3/2*((R-x.l)^2/8)*(x.u-x.g) +
    x.u^3/4-x.l/2-x.distance^2/4

def Box.M (x : Box) (R : ℚ := 96/25) : ℚ := 1+(R+1)^2/(R+1/2)*(x.u-1)
def Box.C (x : Box) (R : ℚ := 96/25) : ℚ := R*(R+2-(3/2)*x.u)/(R+1/2)*(x.u-1)
def sidePrice (a b : ℚ) : ℚ := (max 0 b)^2/a
def Box.kLo (x : Box) (R : ℚ := 96/25) : ℚ :=
  max (-3*x.rbHi-x.C R)
    (sidePrice ((1+x.B)/2) ((x.l+x.g)/2) - R*(x.u-x.g)/2 - 3*x.B -
      3/2*productUpper x.l x.u x.g x.G)
def Box.kHi (x : Box) (R : ℚ := 96/25) : ℚ :=
  min (-3*x.rbLo+x.C R)
    (R*(x.u+x.G)/2 - sidePrice ((1-x.b)/2) ((x.l-x.G)/2) - 3*x.b +
      3/2*productUpper x.l x.u (-x.G) (-x.g))

/-- A verified affine bound on the Fourier term, uniform over the box. -/
structure Charge where
  intercept : ℚ
  slope : ℚ
  radius : ℚ

def basicCharge : Charge := ⟨3,2/9,96/25⟩

def Box.corner (x : Box) (q : Charge) (c r : ℚ) : ℚ :=
  let v := 2*x.M q.radius/3-1/2
  let h := fun k => max (max |c*k| |c*k+(2/5)*(-1/2)|) (max |c*k| |c*k+(2/5)*v|)
  q.intercept+c*x.A q.radius+(max (h (x.kLo q.radius)) (h (x.kHi q.radius)) +q.slope)^2/(4*(c*r+min 0 x.g/5))

def Box.raw (x : Box) (q : Charge) : ℚ :=
  max (max (x.corner q (4097/10000) x.l) (x.corner q (4097/10000) x.u))
    (max (x.corner q (167/400) x.l) (x.corner q (167/400) x.u))

def Box.debit (x : Box) := 43*(997/15000)*((3162/1000)*x.l-x.G-3)

def Box.check (x : Box) (t : ℚ) (q : Charge) : Bool :=
  decide (¬ x.momentConditions) ||
    decide (0 < x.l ∧ x.u ≤ 37/20 ∧ -1 < x.B ∧ x.b < 1 ∧
      0 < (4097/10000)*x.l+min 0 x.g/5 ∧ (x.raw q < t ∨ x.raw q < x.debit))

inductive Axis | rho | beta | gamma

def Box.bisect (x : Box) : Axis → Box × Box
  | .rho => let m := (x.l+x.u)/2; ( {x with u:=m}, {x with l:=m})
  | .beta => let m := (x.b+x.B)/2; ( {x with B:=m}, {x with b:=m})
  | .gamma => let m := (x.g+x.G)/2; ( {x with G:=m}, {x with g:=m})

inductive Cover | leaf | split (axis : Axis) (left right : Cover)

def Cover.check : Cover → Box → ℚ → Charge → Bool
  | .leaf, x, t, q => x.check t q
  | .split axis left right, x, t, q =>
    let (l,r) := x.bisect axis
    left.check l t q && right.check r t q

def entryBox : Box := ⟨1,37/20,-13/20,13/20,-37/20,37/20⟩

end BerryEsseen.Floor42Moment

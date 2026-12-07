module

public import Sharp.RayEnvelope

/-! Polynomial part of the one-sided support test for fifteen summands.
On the known interval [radius,13/3] the fourth-order Gaussian cap has
four polynomial branches. One Horner bound covers each whole branch. -/

@[expose] public section
namespace Sharp.SupportRay

def scale : ℚ := 10350983391/10^10
def root : ℚ := 37416573867/10^10
def excess : ℚ := 15*(scale-1)-1/2
def fifthError : ℚ := (6/5)/(120*14)
def varianceError : ℚ := (51/20)/(48*14*root)

def nextCoeff (branch : Bool) : ℚ :=
  (if branch then 16/25 else -16/25)/(24*root)

noncomputable def inner (positive : Bool) (x : ℝ) : ℝ :=
  let a := (direction positive:ℝ)*(x^3-3*x)/6
  let w := x^4-6*x^2+3
  max ((density:ℝ)*a) (-(density:ℝ)*a/2)
    + (nextCoeff true:ℝ)*|w| + fifthError*(x^5+15*x) + varianceError*(3*x^2-2)

noncomputable def gaussianCap (positive : Bool) (x : ℝ) : ℝ := (scale:ℝ)^3 * inner positive x

noncomputable def momentCap (rho beta : ℚ) (x : ℝ) : ℝ :=
  -x^3+(3/2:ℝ)*rho*x^2+3*beta*x+(rho:ℝ)*excess

def fifteen : Envelope := ⟨14,scale,root⟩

abbrev polynomial := fifteen.polynomial
abbrev check := fifteen.check

theorem sound {positive : Bool} {rho beta radius : ℚ} (h : check positive rho beta radius)
    {x : ℝ} (hl : (radius:ℝ) ≤ x) (hh : x ≤ 13/3) :
    gaussianCap positive x + (score:ℝ)*momentCap rho beta x < 0 := by
  simpa only [Envelope.gaussianCap, Envelope.inner, Envelope.momentCap, gaussianCap, inner, momentCap,
    show fifteen.scale = scale by rfl, show fifteen.nextCoeff true = nextCoeff true by decide +kernel,
    show fifteen.fifthError = fifthError by decide +kernel, show fifteen.varianceError = varianceError by decide +kernel,
    show fifteen.excess = excess by decide +kernel] using Envelope.sound h hl hh

end Sharp.SupportRay

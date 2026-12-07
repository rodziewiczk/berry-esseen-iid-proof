module

public import UniformTail.MassCertificate
public import UniformTail.RoundedDensity
public import Sharp.CountLeafTransport

/-! Rational bounds for the Taylor error and the two phase corrections
in Appendix D. A cell supplies the mass certificate, its phase interval
and the cap on excess variance. -/

@[expose] public section
open Real Set
namespace Sharp.UniformTail

structure DensityCell where
  binomial : MassCertificate
  phase : RationalRange
  noise : ℚ

namespace DensityCell

def baseVariance (c : DensityCell) := varianceMin c.binomial.probability.lo c.binomial.probability.hi

def derivativeBound (c : DensityCell) : ℚ :=
  let r := c.binomial.frequency
  max |1-2*r.lo| |1-2*r.hi|

def errorBound (c : DensityCell) : ℚ :=
  let m := c.binomial
  m.radius^2*(c.noise+c.derivativeBound*m.radius)/(2*m.floor*c.baseVariance*m.vmin)

def phaseTerm (c : DensityCell) (j : ℕ) : RationalRange :=
  let d := c.binomial.delta
  let u := c.phase
  intervalProduct u ⟨d.lo+u.lo/j,d.hi+u.hi/j⟩

def ratioRange (c : DensityCell) : RationalRange :=
  let m := c.binomial
  let v := c.baseVariance
  let B := drift m.probability m.delta
  ⟨1+min 0 (B.lo-m.radius^2/m.floor-c.noise)/(m.floor*v), 1+max 0 B.hi/(m.floor*v)⟩

def logRange (c : DensityCell) : RationalRange :=
  ⟨-c.errorBound-max 0 (c.phaseTerm 3).hi/(2*c.baseVariance),
    c.errorBound-min 0 (c.phaseTerm 4).lo/(2*c.baseVariance)+1/(12*c.binomial.vmin)⟩

def densityRange (c : DensityCell) : RationalRange :=
  let N := c.binomial.floor
  ⟨RationalRoot.lower c.ratioRange.lo*(1+c.logRange.lo/N),
   RationalRoot.upper c.ratioRange.hi/(1-c.logRange.hi/N)⟩

def check (c : DensityCell) : Bool :=
  let m := c.binomial
  decide (0 < c.baseVariance ∧ 0 < c.ratioRange.lo ∧ 0 ≤ c.ratioRange.hi ∧
    (m.radius+c.phase.maxAbs)^2 ≤ m.floor*c.baseVariance ∧
    c.logRange.lo ≤ 0 ∧ 0 ≤ c.logRange.hi ∧ c.logRange.hi < m.floor ∧
    0 ≤ 1+c.logRange.lo/m.floor)

theorem term_mem {c : DensityCell} {d u : ℝ} (hd : c.binomial.delta.Contains d)
    (hu : c.phase.Contains u) (j : ℕ) :
    (c.phaseTerm j).Contains (u*(d+u/j)) := by
  apply intervalProduct_mem hu
  change (((_+_/_):ℚ):ℝ) ≤ _ ∧ _ ≤ (((_+_/_):ℚ):ℝ)
  push_cast
  exact ⟨add_le_add hd.1 (div_le_div_of_nonneg_right hu.1 (Nat.cast_nonneg j)),
    add_le_add hd.2 (div_le_div_of_nonneg_right hu.2 (Nat.cast_nonneg j))⟩

theorem derivative_mem {c : DensityCell} {x : ℝ} (hx : c.binomial.frequency.Contains x) :
    |1-2*x| ≤ (c.derivativeBound:ℝ) := by
  let l : ℝ := c.binomial.frequency.lo
  let h : ℝ := c.binomial.frequency.hi
  have capL := (le_abs_self (1-2*l)).trans (le_max_left |1-2*l| |1-2*h|)
  have capH := (neg_le_abs (1-2*h)).trans (le_max_right |1-2*l| |1-2*h|)
  unfold derivativeBound
  push_cast
  change |1-2*x| ≤ max |1-2*l| |1-2*h|
  apply abs_le.mpr
  constructor <;> linarith only [hx.1,hx.2,capL,capH]

end DensityCell
end Sharp.UniformTail

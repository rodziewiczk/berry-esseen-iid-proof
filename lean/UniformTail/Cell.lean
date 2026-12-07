module

public import UniformTail.DensityCellProof
public import UniformTail.Displacement
public import UniformTail.PhysicalVariances
public import Sharp.ProfileGeometry

/-! A terminal phase certificate names its parent domain. The probability,
count displacement and noise cap used in the Stirling, Gaussian and
incoming-mass estimates are derived from that same domain. -/

@[expose] public section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

structure Cell where
  floor : ℕ
  domain : CountDomain
  phase : RationalRange
  ratio : ℚ
  witness : Phase
  contacts : List ℚ

namespace Cell

def offset (b : Cell) := displacement b.domain b.phase

def window (b : Cell) : MassWindow :=
  ⟨b.floor,b.domain.probability,b.offset.lo,b.ratio⟩

def profile (b : Cell) : Profile := ⟨b.ratio,b.witness.majorant,b.contacts⟩

/-- The two prices are reconstructed from the endpoints and the integer
square-root brackets used in the manuscript. -/
def massCertificate (b : Cell) : MassCertificate :=
  let f := segment b.floor b.domain.probability b.offset
  let root := RationalRoot.upper (varianceMax f.lo f.hi)
  let m : MassCertificate := ⟨b.floor,b.domain.probability,b.offset,root,0⟩
  { m with mass := (39894/100000)/root*m.tangent }

def densityCell (b : Cell) : DensityCell := ⟨b.massCertificate,b.phase,b.domain.noise⟩

/-- The numerical comparison assigns the upper Gaussian density for u ≤ 0
and the lower density for u ≥ 0. The sign of u determines which one provides
a lower bound on the increment. -/
def gainCheck (b : Cell) : Bool :=
  let c := b.domain.separation
  let s := b.witness
  let g := b.densityCell.densityRange
  decide (0 < c ∧ s.gain₀ = 0 ∧ s.gain₂ = 0 ∧
    ((b.phase.hi ≤ 0 ∧ s.gain₁ = -c*g.hi) ∨ (0 ≤ b.phase.lo ∧ s.gain₁ = -c*g.lo)))

theorem gain_le {b : Cell} (valid : b.gainCheck) {u Z : ℝ} (hu : b.phase.Contains u)
    (density : b.densityCell.densityRange.Contains Z) :
    b.witness.allowance (-u/(b.domain.separation:ℝ)) - b.witness.credit ≤ u*Z := by
  obtain ⟨sep,constant,quartic,cases⟩ := of_decide_eq_true valid
  have hc : (b.domain.separation:ℝ) ≠ 0 := ((Rat.cast_pos (K:=ℝ)).mpr sep).ne'
  unfold Phase.allowance
  rw [constant,quartic]
  rcases cases with ⟨hi,slope⟩ | ⟨lo,slope⟩
  · have sign := hu.2.trans ((Rat.cast_nonpos (K:=ℝ)).mpr hi)
    have bound := mul_le_mul_of_nonpos_left density.2 sign
    rw [slope]
    push_cast
    convert bound using 1
    field_simp
    ring
  · have sign := ((Rat.cast_nonneg (K:=ℝ)).mpr lo).trans hu.1
    have bound := mul_le_mul_of_nonneg_left density.1 sign
    rw [slope]
    push_cast
    convert bound using 1
    field_simp
    ring

end Cell
end Sharp.UniformTail

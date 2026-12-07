module

public import UniformTail.CellExclusion

/-! The terminal data store a probability interval, raw threshold interval
and the parent noise bounds. All square-root and displacement endpoints are
reconstructed with rational arithmetic before the geometric checks run. -/

@[expose] public section
namespace Sharp.UniformTail.Cell

def domainFromBounds (N : ℕ) (p H : RationalRange)
    (noise separation outwardLeft outwardRight lowerNoise upperNoise momentFloor : ℚ) : CountDomain :=
  let v := varianceMin p.lo p.hi
  let w := varianceMax p.lo p.hi+noise/N
  let roots : RationalRange := ⟨RationalRoot.lower v,RationalRoot.upper w⟩
  ⟨p,H,noise,separation,outwardLeft,outwardRight,lowerNoise,upperNoise,momentFloor,
    roots,intervalProduct H roots⟩

def geometryCheck (b : Cell) : Bool :=
  decide (2 ≤ b.floor ∧ b.domain.check b.floor ∧ 0 ≤ b.domain.noise ∧ b.massCertificate.check ∧
    b.densityCell.check ∧ b.window.check ∧ b.profile.check ∧
    weightsCheck b.floor b.domain b.phase b.witness ∧ supportCheck b.domain b.witness ∧
    phaseCheck b.phase b.domain b.witness ∧ b.gainCheck ∧ b.witness.check)

theorem geometry_sound {b : Cell} (valid : b.geometryCheck) : b.Geometry := by
  obtain ⟨a,b₁,c,d,e,f,g,h,i,j,k,l⟩ := of_decide_eq_true valid
  exact ⟨a,b₁,c,d,e,f,g,h,i,j,k,l⟩

def check (b : Cell) : Bool :=
  b.geometryCheck && decide (0 < b.massCertificate.mass ∧ 0 < varianceFloor b.domain ∧
    0 < RationalRoot.lower (varianceFloor b.domain) ∧ 0 < RationalRoot.lower ((b.floor:ℚ)-1) ∧
    ((b.witness.credit = 0 ∧ paymentCheck b.floor b.domain b.phase b.witness
      (targetScale b.floor b.domain) b.massCertificate.mass) ∨ b.measuredCheck))

theorem check_sound {b : Cell} (ok : b.check) : b.Checked := by
  obtain ⟨g,data⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,v,r,N,paid⟩ := of_decide_eq_true data
  exact ⟨geometry_sound g,m,v,r,N,paid⟩

end Sharp.UniformTail.Cell

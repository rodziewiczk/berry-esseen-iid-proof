module

public import Sharp.CountLeafCertificate

/-! Data supplied by the replay. The probability, count and phase come from
the rectangle already selected by the cover, so the input cannot substitute
a different reference point or a different majorant. -/

@[expose] public section
namespace Sharp

structure CountLeafInput where
  ratio : ℚ
  contacts : List ℚ
  left : List Endpoint
  right : List Endpoint
  gaussianPrice : ℚ

def CountLeafInput.profile (v : CountLeafInput) (r : CountRectangle) : Profile :=
  ⟨v.ratio, r.witness.val.majorant, v.contacts⟩

def CountLeafInput.check (v : CountLeafInput) (n : ℕ) (r : CountRectangle) (d : CountDomain) : Bool :=
  (v.profile r).check && (IncomingRow.mk r.count r.probability.hi v.ratio).check n &&
    (r.endpoint d r.phase.lo).chain n r.probability.lo v.left &&
    (r.endpoint d r.phase.hi).chain n r.probability.lo v.right &&
    r.checkNoise d n && r.checkCurvatureAt d n &&
    checkVariancePrice (r.displacementAt d n) r.variance.lo (r.varianceMaxWithNoise d n) v.gaussianPrice n &&
    r.priceCheck d v.gaussianPrice n

def CountLeafInput.certify (v : CountLeafInput) {n : ℕ} {r : CountRectangle} {d : CountDomain}
    (ok : v.check n r d = true) : CountLeafCertificate r d n := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨profile, incoming⟩, left⟩, right⟩, noise⟩, curvature⟩, transport⟩, prices⟩ := ok
  exact ⟨v.profile r, rfl, profile, incoming, v.left, v.right, left, right, v.gaussianPrice,
         noise, curvature, transport, prices⟩

end Sharp

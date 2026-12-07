module

public import BerryEsseen.Probability.ConservationDefinitions
public import BerryEsseen.Analysis.GaussianPhase
public import BerryEsseen.Certificates.FourierAndPearsonCerts
public import BerryEsseen.Analysis.CountableGapCharges

/-!
# Conservation estimates before a central gap or phase sign is licensed

All moments and all bounded support gaps belong to the same actual law.
The support and numerical moment bounds below are explicit inputs, not claims
of acquisition. Bounded support supplies genuine moment integrability and
bounds the actual closed-support endpoints of every gap.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The lower fourth-moment contribution cancels exactly; only the upper
bound needs a numerical fourth-moment ceiling. -/
theorem StandardizedLaw.supportGapOmega_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) :
    -(1 / 2 : ℝ) ≤ supportGapOmega P ∧
      supportGapOmega P ≤ 2 * M / 3 - 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := hP.supportGapJ1_bounds h4
  unfold supportGapOmega
  constructor <;> linarith

/-- An unlicensed lower curvature price. No sign hypothesis on gamma or
central-gap hypothesis is used. Positivity follows when c>1/5 since rho>=1.
The inequality itself also makes sense at n=0; conservation uses n>0. -/
theorem StandardizedLaw.conservation_curvature_lower {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) :
    (c - 1 / 5) * thirdAbsoluteMoment P ≤
      c * thirdAbsoluteMoment P + thirdSignedMoment P *
        gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 := by
  have hr : 0 ≤ thirdAbsoluteMoment P := by
    linarith [hP.thirdAbsoluteMoment_ge_one]
  have hgamma := (abs_le.mp (abs_thirdSignedMoment_le_thirdAbsoluteMoment P)).1
  have hphi0 := gaussianPDFReal_nonneg 0 1 (H / Real.sqrt (n : ℝ))
  have hphi : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ≤ 2 / 5 :=
    (gaussianPDFReal_bounds_of_abs_le
      (le_refl |H / Real.sqrt (n : ℝ)|)).2.trans certConstPhi0_upper.le
  have hm := mul_le_mul_of_nonneg_right hgamma hphi0
  have hp := mul_le_mul_of_nonneg_left hphi hr
  nlinarith

/-- An a.e. closed-radius bound also bounds both endpoints of every actual
bounded support gap, including endpoints that are atoms. -/
theorem boundedSupportGap_endpoints_of_ae_abs_le {P : ProbabilityMeasure ℝ}
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (g : BoundedSupportGap P) : -R ≤ g.left ∧ g.right ≤ R := by
  have hs : (P : Measure ℝ).support ⊆ {x : ℝ | |x| ≤ R} :=
    Measure.support_subset_of_isClosed (isClosed_le continuous_abs continuous_const) hR
  exact ⟨(abs_le.mp (hs g.left_mem)).1, (abs_le.mp (hs g.right_mem)).2⟩

/-- The universal negative-gap charge for all canonical gaps of the actual
law. Moment integrability and gap endpoint bounds follow from hR. -/
theorem StandardizedLaw.supportGap_negative_charge_le_six
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6) :
    3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P +
        (15 / 4) * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  exact hP.countable_universal_negative_gap_charge_le_six (boundedSupportGaps P)
    hR hR6 (fun g => (boundedSupportGap_endpoints_of_ae_abs_le hR g).1)

/-- A coarse constant-term envelope valid before central-gap licensing.
Its arguments are a cap on |beta|, a signed lower bound on gamma, and rho. -/
def unlicensedRemainderA (b gammaLower rho : ℝ) : ℝ :=
  (3 * b / 2) * (rho + 1) + (3 / 8) * rho ^ 2 * (rho + 1) +
    (15 / 4) * (rho - gammaLower) + (8 / 27) * rho ^ 3 +
    (3 * b / 2 - 1 / 2) * rho

/-- Only the cubic and quadratic terms affect convexity. The beta and gamma
parameters enter affinely, so their signs need not be restricted here. -/
theorem convexOn_unlicensedRemainderA (b gammaLower : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (unlicensedRemainderA b gammaLower) := by
  refine ⟨convex_Ici 0, fun x hx y hy a d ha hd had => ?_⟩
  have h3 := (convexOn_pow 3).2 hx hy ha hd had
  have h2 := (convexOn_pow 2).2 hx hy ha hd had
  simp only [smul_eq_mul] at h3 h2 ⊢
  have hconst : 3 * b / 2 - 15 * gammaLower / 4 =
      (a + d) * (3 * b / 2 - 15 * gammaLower / 4) := by
    rw [had, one_mul]
  unfold unlicensedRemainderA
  nlinarith

/-- Segment form matching the A-convexity input of the four-corner theorem,
including singleton rho cells and both closed interpolation endpoints. -/
theorem unlicensedRemainderA_seg_le (b gammaLower : ℝ) {r₀ r₁ t : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    unlicensedRemainderA b gammaLower ((1 - t) * r₀ + t * r₁) ≤
      (1 - t) * unlicensedRemainderA b gammaLower r₀ +
        t * unlicensedRemainderA b gammaLower r₁ := by
  exact (convexOn_unlicensedRemainderA b gammaLower).2 hr₀ hr₁
    (sub_nonneg.mpr ht₁) ht₀ (by ring)

/-- The literal constant term inside the c multiplier of the actual
conservation remainder is bounded by the unlicensed polynomial. The support
bound supplies all fourth/fifth integrability; no supplied moment identities,
finite-gap approximation, or acquired defect bound is assumed. -/
theorem StandardizedLaw.conservation_constantTerm_le_unlicensedA
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R b gammaLower : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b)
    (hgamma : gammaLower ≤ thirdSignedMoment P) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
      kqMoment P ≤ unlicensedRemainderA b gammaLower (thirdAbsoluteMoment P) := by
  have hr : 0 ≤ thirdAbsoluteMoment P := thirdAbsoluteMoment_nonneg P
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  obtain ⟨hJ0, _, hJ⟩ := hP.supportGapJ_bounds
  have hbeta : signedSecondMoment P * supportGapJ P ≤ b * (thirdAbsoluteMoment P + 1) :=
    mul_le_mul ((le_abs_self _).trans hb) hJ hJ0 hb0
  have hgap := hP.supportGap_negative_charge_le_six hR hR6
  have hgapJ := mul_le_mul_of_nonneg_left hJ
    (show (0 : ℝ) ≤ (3 / 8) * thirdAbsoluteMoment P ^ 2 by positivity)
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hR 5
  have hkq := hP.neg_kqMoment_le_cubic h5
  have hbr := mul_le_mul_of_nonneg_right hb hr
  unfold unlicensedRemainderA
  nlinarith

/-- Endpoint cap for K1 on a rho cell contained in [1,37/20]. -/
def unlicensedK1Cap (b rhoUpper : ℝ) : ℝ :=
  6 * rhoUpper - (3 / 2) * rhoUpper ^ 2 + 3 * b

/-- Since 6r-3r²/2 increases up to r=2, the upper rho endpoint bounds K1
on the full cell, including rho=rhoUpper=37/20. -/
theorem StandardizedLaw.abs_k1Moment_le_of_rho_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R b rhoUpper : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b)
    (hrho : thirdAbsoluteMoment P ≤ rhoUpper) (hu : rhoUpper ≤ 37 / 20) :
    |k1Moment P| ≤ unlicensedK1Cap b rhoUpper := by
  have hsix : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6 := hR.mono fun _ hx => hx.trans hR6
  have hk := hP.abs_k1Moment_le hsix (hrho.trans hu)
  have hmono := mul_nonneg (sub_nonneg.mpr hrho)
    (show 0 ≤ 4 - rhoUpper - thirdAbsoluteMoment P by linarith)
  unfold unlicensedK1Cap
  nlinarith

/-- The symmetric K1 interval used by the linear-term corner maximum. -/
theorem StandardizedLaw.k1Moment_mem_Icc_of_rho_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R b rhoUpper : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b)
    (hrho : thirdAbsoluteMoment P ≤ rhoUpper) (hu : rhoUpper ≤ 37 / 20) :
    k1Moment P ∈ Set.Icc (-unlicensedK1Cap b rhoUpper) (unlicensedK1Cap b rhoUpper) :=
  abs_le.mp (hP.abs_k1Moment_le_of_rho_le hR hR6 hb hrho hu)

end BerryEsseen

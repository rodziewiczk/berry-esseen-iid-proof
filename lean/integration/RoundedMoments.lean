module

public import integration.RoundedSupport
public import Sharp.ContactCubic
public import BerryEsseen.Probability.ConservationDefinitions
public import BerryEsseen.Analysis.ContactGapCalculus

/-! Identify the manuscript's rounded moments with the actual gap sums
in the optimizer's conservation identity. The same rounding map appears
in all three integrals. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.RoundedSupport

private theorem ftc {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') (u v : ℝ) :
    (∫ t in u..v, f v-f t) = ∫ t in u..v, (t-u)*f' t := by
  have byParts := integral_sub_endpoint_eq_neg_integral_mul_deriv hd hc u v
  rw [← neg_neg (∫ t in u..v, (t-u)*f' t),← byParts,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem first_moment {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) :
    2*expectation P id = thirdSignedMoment P+supportGapJ P := by
  have moments := law.integral_abs_and_id_mul_zeroBiasDensity
  have base : Integrable (fun t => zeroBiasDensity P t*id t) := by
    simpa only [id_eq,mul_comm] using moments.2.1
  have finite := (correction law compact continuous_id base).tsum_eq
  have area (g : BoundedSupportGap P) : zeroBiasDensity P g.right *
      (∫ t in g.left..g.right, id g.right-id t) = (1/2:ℝ)*(boundedSupportGaps P).charge g := by
    dsimp only [id_eq]
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => g.right) (g:=fun t : ℝ => t) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    unfold GapFamily.charge GapFamily.tau boundedSupportGaps
    dsimp only
    simp only [smul_eq_mul]
    ring
  simp_rw [area] at finite
  rw [tsum_mul_left] at finite
  change _*supportGapJ P = expectation P id - ∫ t, zeroBiasDensity P t*t at finite
  have gamma := moments.2.2.2
  simp_rw [mul_comm _ (zeroBiasDensity P _)] at gamma
  linarith only [finite,gamma]

theorem second_moment {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) :
    (expectation P (fun t => t^2)-1)/2 = supportGapOmega P := by
  have h4 := integrable_pow_of_isCompact_support compact 4
  have base := law.integral_sq_mul_zeroBiasDensity h4
  have finite := (correction law compact (continuous_id.pow 2) base.1).tsum_eq
  have area (g : BoundedSupportGap P) : zeroBiasDensity P g.right *
      (∫ t in g.left..g.right, g.right^2-t^2) = 2*(boundedSupportGaps P).charge1 g := by
    have deriv (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1
      ring
    rw [ftc deriv (by fun_prop)]
    have pull : (fun t => (t-g.left)*(2*t)) = fun t => 2*((t-g.left)*t) := by
      funext t; ring
    rw [pull,intervalIntegral.integral_const_mul]
    change _ = 2*(zeroBiasDensity P g.right*(∫ t in g.left..g.right, (t-g.left)*t))
    ring
  change (∑' g : BoundedSupportGap P, zeroBiasDensity P g.right *
    (∫ t in g.left..g.right, g.right^2-t^2)) = _ at finite
  simp_rw [area] at finite
  rw [tsum_mul_left] at finite
  change 2*supportGapJ1 P = expectation P (fun t => t^2)-∫ t, zeroBiasDensity P t*t^2 at finite
  unfold supportGapOmega
  linarith only [finite,base.2]

theorem absolute_third {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) :
    expectation P (fun t => |t|^3) = fifthAbsoluteMoment P/4+3*supportGapJ2 P := by
  have base := law.integral_abs_cube_mul_zeroBiasDensity (integrable_abs_pow_of_isCompact_support compact 5)
  have finite := (correction law compact (continuous_abs.pow 3) base.1).tsum_eq
  have area (g : BoundedSupportGap P) : zeroBiasDensity P g.right *
      (∫ t in g.left..g.right, |g.right|^3-|t|^3) = 3*(boundedSupportGaps P).charge2 g := by
    rw [ftc hasDerivAt_abs_cube (by fun_prop)]
    have pull : (fun t => (t-g.left)*(3*t*|t|)) = fun t => 3*((t-g.left)*t*|t|) := by
      funext t; ring
    rw [pull,intervalIntegral.integral_const_mul]
    change _ = 3*(zeroBiasDensity P g.right*(∫ t in g.left..g.right, (t-g.left)*t*|t|))
    ring
  change (∑' g : BoundedSupportGap P, zeroBiasDensity P g.right *
    (∫ t in g.left..g.right, |g.right|^3-|t|^3)) = _ at finite
  simp_rw [area] at finite
  rw [tsum_mul_left] at finite
  change 3*supportGapJ2 P = expectation P (fun t => |t|^3)-∫ t, zeroBiasDensity P t*|t|^3 at finite
  linarith only [finite,base.2]

private theorem linearity {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b : ℝ) :
    expectation P (fun t => a*f t+b*g t-h t) =
      a*expectation P f + b*expectation P g-expectation P h := by
  let w := fun (f : ℝ → ℝ) t => zeroBiasDensity P t*f (point P t)
  have f₁ := (integrable law compact hf).const_mul a
  have f₂ := (integrable law compact hg).const_mul b
  have eq : w (fun t => a*f t+b*g t-h t) =
      fun t => (a*w f t+b*w g t)-w h t := by funext t; dsimp [w]; ring
  change integral volume (w (fun t => a*f t+b*g t-h t)) =
    a*(∫ t, w f t)+b*(∫ t, w g t)-(∫ t, w h t)
  rw [eq,integral_sub (f:=fun t => a*w f t+b*w g t) (g:=w h) (f₁.add f₂) (integrable law compact hh),
    integral_add (f:=fun t => a*w f t) (g:=fun t => b*w g t) f₁ f₂,integral_const_mul,integral_const_mul]

theorem payoff_expectation {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) (r beta : ℝ) :
    expectation P (ContactCubic.payoff r beta) =
      3*beta*expectation P id + (3*r/2)*expectation P (fun t => t^2) -
        expectation P (fun t => |t|^3) := by
  have form : ContactCubic.payoff r beta = fun t => (3*beta)*id t+(3*r/2)*t^2-|t|^3 := by
    funext t; unfold ContactCubic.payoff; dsimp only [id_eq]; ring
  rw [form]
  exact linearity law compact continuous_id (by fun_prop) (by fun_prop) _ _

theorem payoff_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {r b : ℚ} (r₀ : 0 ≤ r) (b₀ : 0 ≤ b)
    {beta : ℝ} (hb : |beta| ≤ (b:ℝ)) :
    expectation P (ContactCubic.payoff r beta) - r/2 ≤ (ContactCubic.price r b:ℝ) := by
  let K : ℝ := ContactCubic.price r b + (r:ℝ)/2
  have cost (t : ℝ) : ContactCubic.payoff r beta (point P t) ≤ K := by
    dsimp only [K]
    linarith only [ContactCubic.upper r₀ b₀ hb (point P t)]
  have integral := integral_mono (integrable law compact (f:=ContactCubic.payoff r beta)
      (by unfold ContactCubic.payoff; fun_prop))
    (law.integral_zeroBiasDensity.1.mul_const K)
    (fun t => mul_le_mul_of_nonneg_left (cost t) (law.zeroBiasDensity_nonneg t))
  rw [integral_mul_const,law.integral_zeroBiasDensity.2.2.2,one_mul] at integral
  change expectation P _ ≤ K at integral
  dsimp only [K] at integral
  linarith only [integral]

/-- This is the constant coefficient in the upstream remainder. It can
therefore be bounded by charging one cubic to the rounded distribution. -/
theorem conservation_constant {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) :
    expectation P (ContactCubic.payoff (thirdAbsoluteMoment P) (signedSecondMoment P))-
      thirdAbsoluteMoment P/2 =
    3*signedSecondMoment P*supportGapJ P/2+3*thirdAbsoluteMoment P*supportGapJ1 P-
      3*supportGapJ2 P-kqMoment P := by
  have first : expectation P id = (thirdSignedMoment P+supportGapJ P)/2 := by
    linarith only [first_moment law compact]
  have second : expectation P (fun t => t^2) = 2*supportGapJ1 P+fourthMoment P/3 := by
    have eq := second_moment law compact
    unfold supportGapOmega at eq
    linarith only [eq]
  rw [payoff_expectation law compact,first,second,absolute_third law compact]
  unfold kqMoment kqFromMoments
  ring

theorem jensen {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) :
    (expectation P id)^2 ≤ expectation P (fun t => t^2) := by
  let m := expectation P id
  have const : expectation P (fun _ => -(m^2)) = -(m^2) := by
    rw [expectation,integral_mul_const,law.integral_zeroBiasDensity.2.2.2,one_mul]
  have expand := linearity law compact (f:=fun t => t^2) (g:=id) (h:=fun _ => -(m^2))
    (by fun_prop) continuous_id continuous_const 1 (-2*m)
  have pos : 0 ≤ expectation P (fun t => 1*t^2+(-2*m)*id t- -(m^2)) := by
    apply integral_nonneg
    intro t
    exact mul_nonneg (law.zeroBiasDensity_nonneg _) (by
      dsimp only [id_eq]; nlinarith only [sq_nonneg (point P t-m)])
  rw [expand,const] at pos
  change m^2 ≤ _
  change 0 ≤ 1*expectation P (fun t => t^2)+(-2*m)*m- -(m^2) at pos
  linarith only [pos]

/-- The first pass uses the coarse lower bound zero for the rounded
second moment. A previous defect bound tightens it by Jensen's inequality. -/
theorem omega_bounds {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {M : ℝ} (four : fourthMoment P ≤ M) :
    -(1/2) ≤ supportGapOmega P ∧ supportGapOmega P ≤ 2*M/3-1/2 ∧
      ∀ lower : ℝ, lower ≤ ((3+Real.sqrt 10)*thirdAbsoluteMoment P+
          2*thirdSignedMoment P-supportGapDefect P)/6 →
        ((max 0 lower)^2-1)/2 ≤ supportGapOmega P := by
  have variance := jensen law compact
  have second := second_moment law compact
  have j := law.supportGapJ1_bounds (integrable_pow_of_isCompact_support compact 4)
  have lower : -(1/2) ≤ supportGapOmega P := by
    linarith only [second,variance,sq_nonneg (expectation P id)]
  refine ⟨lower,?_,?_⟩
  · unfold supportGapOmega
    linarith only [j.2,four]
  intro v hv
  rcases le_or_gt v 0 with neg | pos
  · rw [max_eq_left neg]; linarith only [lower]
  rw [max_eq_right pos.le]
  have id : ((3+Real.sqrt 10)*thirdAbsoluteMoment P+2*thirdSignedMoment P-supportGapDefect P)/6 =
      expectation P _root_.id := by
    have first := first_moment law compact
    unfold supportGapDefect GapFamily.defect
    unfold supportGapJ at first
    linarith only [first]
  have sq := pow_le_pow_left₀ pos.le (hv.trans_eq id) 2
  linarith only [sq,variance,second]

end Sharp.RoundedSupport

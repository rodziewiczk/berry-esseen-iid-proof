module

public import Sharp.SignThirdMoment
public import BerryEsseen.Analysis.GaussianTailBounds
public import Sharp.EsseenConstant
public import Sharp.CountMomentSegment

/-! Lower bound on the increase of the third absolute moment over the
Bernoulli reference. The quadratic remainder for (1+x)^(3/2) is shared by
the two signs, as in the fixed-jump normalization price. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory
namespace Sharp

theorem sqrt_cube_upper {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (1+x))^3 ≤ 1+3*x/2+3*x^2/8 := by
  have h := Real.sq_sqrt (show 0 ≤ 1+x by linarith)
  have hsq : ((Real.sqrt (1+x))^3)^2 = (1+x)^3 := by rw [← pow_mul,pow_mul' _ 3 2,h]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hsq]
  nlinarith only [pow_nonneg hx 3,pow_nonneg hx 4]

def bernoulliMoment (v : ℝ) : ℝ := (1-2*v)/Real.sqrt v

/-- x is the increase of variance in units of the Bernoulli variance v.
The cap U is given in the units of the full n-term variance budget. -/
theorem bernoulli_scale_growth {v vmin L U n : ℝ} (hm : 0 < vmin) (hv : vmin ≤ v)
    (hh : v ≤ 1/2) (hL : 0 ≤ L) (hU : L ≤ U) (hn : 0 < n) :
    bernoulliMoment v*(Real.sqrt (v+L/n))^3 ≤ v*(1-2*v) +
      L/n*(3*(1-2*v)/2+3*(1-2*vmin)*U/(8*n*vmin)) := by
  have hv₀ := hm.trans_le hv
  let x := L/(n*v)
  have hx : 0 ≤ x := div_nonneg hL (mul_pos hn hv₀).le
  have he : v*x = L/n := by dsimp [x]; field_simp
  have root : Real.sqrt (v+L/n) = Real.sqrt v * Real.sqrt (1+x) := by
    rw [← Real.sqrt_mul hv₀.le]; congr 1; linarith only [he]
  have scale : bernoulliMoment v * (Real.sqrt (v+L/n))^3 =
      v*(1-2*v)*(Real.sqrt (1+x))^3 := by
    rw [root,mul_pow,bernoulliMoment,pow_succ (Real.sqrt v) 2,Real.sq_sqrt hv₀.le]
    field_simp [(Real.sqrt_pos.mpr hv₀).ne']
  have coef := mul_nonneg hv₀.le (show 0 ≤ 1-2*v by linarith)
  have bound := mul_le_mul_of_nonneg_left (sqrt_cube_upper hx) coef
  have hxmax : x ≤ U/(n*vmin) := by
    apply (div_le_div_iff₀ (mul_pos hn hv₀) (mul_pos hn hm)).mpr
    have a := mul_le_mul hU hv hm.le (hL.trans hU)
    linarith only [mul_le_mul_of_nonneg_left a hn.le]
  have rate := mul_le_mul (show 1-2*v ≤ 1-2*vmin by linarith) hxmax hx
    (show 0 ≤ 1-2*vmin by linarith)
  have adj := mul_le_mul_of_nonneg_left rate (show 0 ≤ v*x from mul_nonneg hv₀.le hx)
  rw [scale,← he]
  simp only [div_eq_mul_inv,mul_inv_rev] at bound adj ⊢
  linarith only [bound,adj]

/-- Both conditional cubic terms are kept. Their coefficients are charged
to the corresponding sign rather than optimized independently. -/
theorem third_moment_charge {v vmin L₀ L₁ U n p ρ z₀ z₁ : ℝ} (hm : 0 < vmin) (hv : vmin ≤ v)
    (hh : v ≤ 1/2) (hl : 0 ≤ L₀) (hu : 0 ≤ L₁) (hU : L₀+L₁ ≤ U) (hn : 0 < n)
    (moment : ρ*(Real.sqrt (v+(L₀+L₁)/n))^3 =
      v*(1-2*v)+(L₀*(3*p-z₀)+L₁*(3*(1-p)+z₁))/n) :
    let loss := 3*(1-2*vmin)*U/(8*n*vmin)
    (L₀*(3*p-z₀-3*(1-2*v)/2-loss) + L₁*(3*(1-p)+z₁-3*(1-2*v)/2-loss))/n ≤
      (ρ-bernoulliMoment v)*(Real.sqrt (v+(L₀+L₁)/n))^3 := by
  intro loss
  have h := bernoulli_scale_growth hm hv hh (add_nonneg hl hu) hU hn
  rw [sub_mul,moment]
  apply le_sub_iff_add_le.mpr
  apply (add_le_add_right h _).trans_eq
  dsimp only [loss]
  ring

namespace IidCounts
open MeasureTheory

theorem conditional_skew {ν : Measure ℝ} {c z : ℝ} (hc : 0 < c)
    (h : conditionalMoment ν c 3 = conditionalMoment ν c 2*z) :
    third ν = second ν*(c*z) := by
  rw [conditionalMoment_div,conditionalMoment_div] at h
  change third ν/c^3 = second ν/c^2*z at h
  field_simp [hc.ne'] at h
  linarith only [h]

/-- Physical input to the cubic price, with both variance amounts in the
units of the n-term budget. z₀ and z₁ are in the unscaled noise coordinate. -/
theorem physical_third_moment_charge {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n vmin U z₀ z₁ : ℝ} (hn : 0 < n) (hm : 0 < vmin)
    (hv : vmin ≤ p P*(1-p P)) :
    let ν₀ := lowerNoise P (gap P)
    let ν₁ := upperNoise P (gap P)
    let L₀ := n*(1-p P)*second ν₀
    let L₁ := n*p P*second ν₁
    let v := p P*(1-p P)
    let loss := 3*(1-2*vmin)*U/(8*n*vmin)
    L₀+L₁ ≤ U → third ν₀ = second ν₀*z₀ → third ν₁ = second ν₁*z₁ →
    (L₀*(3*p P-z₀-3*(1-2*v)/2-loss) + L₁*(3*(1-p P)+z₁-3*(1-2*v)/2-loss))/n ≤
      (thirdAbsoluteMoment P-bernoulliMoment v)*(Real.sqrt (totalVariance P))^3 := by
  intro ν₀ ν₁ L₀ L₁ v loss cap sk₀ sk₁
  have hp : 0 ≤ p P := by unfold p; positivity
  have hq : 0 ≤ 1-p P := by
    have hmass := congrArg (fun r : NNReal => (r:ℝ)) (Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi)
    change (P (Set.Ioi 0)ᶜ : ℝ)+p P = 1 at hmass
    have : (0:ℝ) ≤ (P (Set.Ioi 0)ᶜ : ℝ) := by positivity
    linarith
  have s₀ : 0 ≤ second ν₀ := integral_nonneg fun x => sq_nonneg x
  have s₁ : 0 ≤ second ν₁ := integral_nonneg fun x => sq_nonneg x
  have scale : v+(L₀+L₁)/n = totalVariance P := by
    dsimp only [v,L₀,L₁,ν₀,ν₁,totalVariance]; field_simp; ring
  have root : Real.sqrt (totalVariance P) = (gap P)⁻¹ := by
    have hg := gap_pos hP
    have eq : totalVariance P = ((gap P)⁻¹)^2 := by
      field_simp [hg.ne']; linarith only [gap_sq_mul_total hP]
    rw [eq,Real.sqrt_sq (inv_nonneg.mpr hg.le)]
  have physical : thirdAbsoluteMoment P*(Real.sqrt (v+(L₀+L₁)/n))^3 =
      v*(1-2*v)+(L₀*(3*p P-z₀)+L₁*(3*(1-p P)+z₁))/n := by
    have h := normalized_third_moment hP
    change _ = v*(1-2*v)+3*v*(second ν₀+second ν₁)-(1-p P)*third ν₀+p P*third ν₁ at h
    rw [sk₀,sk₁] at h
    rw [scale,root,inv_pow,← div_eq_mul_inv,h]
    dsimp only [v,L₀,L₁]; field_simp; ring
  have hhalf : v ≤ 1/2 := by dsimp [v]; nlinarith only [sq_nonneg (p P-1/2)]
  have price := third_moment_charge hm hv hhalf (mul_nonneg (mul_nonneg hn.le hq) s₀)
    (mul_nonneg (mul_nonneg hn.le hp) s₁) cap hn physical
  rwa [← scale]

end IidCounts
end Sharp

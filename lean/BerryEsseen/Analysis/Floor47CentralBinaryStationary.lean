module

public import BerryEsseen.Analysis.BinaryCountLocationStationary
import all BerryEsseen.Analysis.BinaryCountLocationStationary

/-! # The upper count cannot maximize on a surviving central row

A bounded raw threshold puts the count within one of its mean. On this
smaller interval the Stirling estimate controls the logarithmic mass
correction already at index 329. The derivative at any nonnegative
count displacement is then strictly positive. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace BerryEsseen

/-- At the right edge of the range the larger Bernoulli variance improves
the constant term in the Stirling bound. -/
private def tiltBase (p : ℝ) : ℝ :=
  if p ≤ 441/1000 then 89/250 else 17/50

private theorem central_mass_tilt {n k : ℕ} (hn : 329 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Icc (191/500 : ℝ) (111/250))
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let v := p*(1-p)
    ∃ ζ : ℝ, Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt v * Real.exp (-δ^2/(2*n*v)+ζ) ∧
      |ζ| ≤ ((21/40)*δ+tiltBase p)/(n:ℝ) := by
  let δ := (k:ℝ) - n*p
  let Δ := δ + 1/10000
  let r := p-Δ/329
  let v := r*(1-r)
  change 0 ≤ δ ∧ δ ≤ 1 at hδ
  have hΔ : 0 < Δ ∧ Δ ≤ 101/100 := by dsimp [Δ]; constructor <;> linarith only [hδ.1,hδ.2]
  have hr : 3789/10000 ≤ r ∧ r ≤ 111/250 := by dsimp [r]; constructor <;> linarith only [hp.1,hp.2,hΔ.1,hΔ.2]
  have hv : 2353/10000 ≤ v := by
    have h := mul_one_sub_mono_Iic_half hr.1 (by linarith only [hr.2] : r ≤ 1/2)
    dsimp only [v]; linarith only [h]
  have vp : 0 < v := by linarith only [hv]
  obtain ⟨ζ,hm,hζ⟩ := sqrt_mul_bernoulliSumMass_stirling_tilt (by decide : 0 < 329) hn hk
    (l:=p) (h:=111/250) ⟨le_rfl,hp.2⟩ hΔ.1 (by change 0 < r; linarith only [hr.1]) (by norm_num; linarith only [hΔ.2])
    (by change 1 < (329:ℝ)*r; linarith only [hr.1])
    (show |(k:ℝ)-n*p| ≤ Δ by change |δ| ≤ Δ; rw [abs_of_nonneg hδ.1]; dsimp [Δ]; linarith)
  refine ⟨ζ, hm, hζ.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
  change (1-2*r)*Δ/(2*v) + 1/(12*v)+(1-2*r)*Δ^3/(6*329*v^2) ≤ 21/40*δ+tiltBase p
  have a : (1-2*r)*Δ/(2*v) ≤ (13/25)*Δ := by
    apply (div_le_iff₀ (by positivity)).2
    have t : 1-2*r ≤ (13/25)*(2*v) := by linarith only [hr.1,hv]
    linarith only [mul_le_mul_of_nonneg_right t hΔ.1.le]
  have b : 1/(12*v) ≤ tiltBase p-1/10000 := by
    unfold tiltBase
    split
    · apply (div_le_iff₀ (by positivity)).2
      linarith only [hv]
    · rename_i edge
      have hr' : 437/1000 ≤ r := by dsimp [r]; linarith only [le_of_not_ge edge,hΔ.2]
      have bound := mul_one_sub_mono_Iic_half hr' (by linarith only [hr.2] : r ≤ 1/2)
      apply (div_le_iff₀ (by positivity)).2
      dsimp only [v]
      linarith only [bound]
  have e : (1-2*r)*Δ^3/(6*329*v^2) ≤ Δ/400 := by
    apply (div_le_iff₀ (by positivity)).2
    have square := pow_le_pow_left₀ hΔ.1.le hΔ.2 2
    have top := mul_le_mul (show 1-2*r ≤ 1211/5000 by linarith only [hr.1]) square
      (sq_nonneg _) (by norm_num)
    have bottom := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2353/10000) hv 2
    have step : (1-2*r)*Δ^2 ≤ (6*329*v^2)/400 := by linarith only [top,bottom]
    nlinarith only [mul_le_mul_of_nonneg_right step hΔ.1.le]
  dsimp only [Δ] at a e
  linarith only [a,b,e,hδ.1]

/-- After the leading mass terms cancel, the target term only has to pay
the Stirling error and its exponential remainder. -/
private theorem slope_pos_of_margin {n k : ℕ} (hn : 329 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (191/500 : ℝ) (111/250)) (hT : 0 ≤ T)
    (margin : (2/5)*(tiltBase p+1/400) < T*(3*(1-2*p)))
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) :
    0 < binaryParameterSlope n k (k+1) 1 T p := by
  let δ := (k:ℝ)-(n:ℝ)*p
  let v := p*(1-p)
  let f := gaussianPDFReal 0 1 (bernoulliSumAtom p n k)
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hv : 0 < v := mul_pos hpI.1 (sub_pos.mpr hpI.2)
  have hv' : v ≤ 1/4 := by dsimp [v]; nlinarith only [sq_nonneg (p-1/2)]
  have hw : 0 ≤ 1-2*p := by linarith only [hp.2]
  have hn' : (329:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  obtain ⟨ζ,hm,hζ⟩ := central_mass_tilt hn hk.le hp hδ
  change 0 ≤ δ ∧ δ ≤ 1 at hδ
  change |ζ| ≤ ((21/40)*δ+tiltBase p)/n at hζ
  let E := Real.exp ζ
  have base_le : tiltBase p ≤ 89/250 := by unfold tiltBase; split <;> norm_num
  have base_pos : 0 ≤ tiltBase p+1/400 := by unfold tiltBase; split <;> norm_num
  have hz₁ : |ζ| ≤ (9/10)/(n:ℝ) := hζ.trans (div_le_div_of_nonneg_right
    (by linarith only [hδ.2,base_le]) hn0.le)
  have inv : (9/10)/(n:ℝ) ≤ 1/350 :=
    (div_le_iff₀ hn0).mpr (by linarith only [hn'])
  have he := (exp_sub_one_sub_bounds (by linarith only [le_abs_self ζ,hz₁,inv] : ζ ≤ 1/2)).2
  have hres : ζ^2 ≤ (1/400)/(n:ℝ) := by
    have inv' : (9/10)/(n:ℝ) ≤ 11/4000 :=
      (div_le_iff₀ hn0).mpr (by linarith only [hn'])
    have h := mul_le_mul hz₁ (hz₁.trans inv') (abs_nonneg ζ) (by positivity)
    rw [← sq, sq_abs] at h
    calc ζ^2 ≤ (9/10)/(n:ℝ)*(11/4000) := h
         _ = ((9/10)*(11/4000))/(n:ℝ) := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hn0.le
  have hnear : -((21/40)*δ+(tiltBase p+1/400)) ≤ (n:ℝ)*(1-E) := by
    have h : E-1 ≤ (((21/40)*δ+tiltBase p) + 1/400)/(n:ℝ) := by
      rw [add_div]; dsimp only [E]; linarith only [he,hres,le_abs_self ζ,hζ]
    linarith only [(le_div_iff₀ hn0).mp h]
  have hhalf : (3/5:ℝ) ≤ E := by
    dsimp only [E]; linarith only [Real.add_one_le_exp ζ,neg_le_abs ζ,hz₁,inv]
  have hq : δ ≤ δ/(1-p) := (le_div_iff₀ (sub_pos.mpr hpI.2)).mpr
    (by linarith only [mul_nonneg hδ.1 hpI.1.le])
  have hY : -(tiltBase p+1/400) ≤ (n:ℝ)*(1-E)+δ/(1-p)*E+δ*(1-2*p)/(2*v) := by
    have hmul := mul_le_mul hq hhalf (by norm_num) (hδ.1.trans hq)
    have hpos : 0 ≤ δ*(1-2*p)/(2*v) := by positivity [hδ.1,show 0 ≤ 1-2*p by linarith only [hw]]
    linarith only [hmul,hnear,hpos,hδ.1]
  have hratio : 3*(1-2*p) ≤ (1+2*v)*(1-2*p)/(2*v) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hv' hw]
  have htarget := mul_le_mul_of_nonneg_left hratio hT
  have hf' : f ≤ 2/5 := ((gaussianPDFReal_bounds_of_abs_le (le_refl |bernoulliSumAtom p n k|)).2).trans
    gaussianPDFReal_zero_lt_two_fifths.le
  have hf0 : 0 ≤ f := gaussianPDFReal_nonneg _ _ _
  have hstat := scaled_slope_identity (T := T) hk hpI (binaryCountLocation_scaled_mass_of_tilt hv hm)
  change binaryParameterSlope n k (k+1) 1 T p * Real.sqrt v =
    f*((n:ℝ)*(1-E)+δ/(1-p)*E+δ*(1-2*p)/(2*v))+T*((1+2*v)*(1-2*p)/(2*v)) at hstat
  apply pos_of_mul_pos_left (b := Real.sqrt v) _ (Real.sqrt_nonneg _)
  linarith only [hstat,htarget,mul_le_mul_of_nonneg_left hY hf0,mul_le_mul_of_nonneg_right hf' base_pos,margin]

/-- Every nonnegative central count displacement has positive parameter slope
at the sharp target, already for the rows that can survive from index 329. -/
theorem centralBinary_slope_pos_from_329 {n k : ℕ} (hn : 329 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (191/500 : ℝ) (111/250)) (hT : 4097/10000 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) : 0 < binaryParameterSlope n k (k+1) 1 T p := by
  apply slope_pos_of_margin hn hk hp (by linarith) _ hδ
  unfold tiltBase
  split
  · rename_i edge
    have h := mul_le_mul hT (show 3*(1-2*p) ≥ 177/500 by linarith only [edge])
      (by norm_num) (by linarith : 0 ≤ T)
    linarith only [h]
  · have h := mul_le_mul hT (show 3*(1-2*p) ≥ 42/125 by linarith only [hp.2])
      (by norm_num) (by linarith : 0 ≤ T)
    linarith only [h]

/-- Specialization to the narrower rectangle at 361. -/
theorem centralBinary_slope_pos_from_361 {n k : ℕ} (hn : 361 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (48/125 : ℝ) (111/250)) (hT : 4097/10000 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) : 0 < binaryParameterSlope n k (k+1) 1 T p :=
  centralBinary_slope_pos_from_329 (by omega) hk ⟨by linarith only [hp.1],hp.2⟩ hT hδ

/-- Specialization to the former starting index. -/
theorem centralBinary_slope_pos_from_394 {n k : ℕ} (hn : 394 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (48/125 : ℝ) (111/250)) (hT : 4097/10000 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) : 0 < binaryParameterSlope n k (k+1) 1 T p :=
  centralBinary_slope_pos_from_361 (by omega) hk hp hT hδ

/-- The previously certified central strip at index 396. -/
theorem centralBinary_slope_pos_from_396 {n k : ℕ} (hn : 396 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (48/125 : ℝ) (221/500)) (hT : 4097/10000 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) : 0 < binaryParameterSlope n k (k+1) 1 T p :=
  centralBinary_slope_pos_from_361 (by omega) hk ⟨hp.1,by linarith only [hp.2]⟩ hT hδ

/-- On the narrower probability interval from index 1000 the same
comparison already holds at the lower score of 2/5. -/
theorem centralBinary_slope_pos {n k : ℕ} (hn : 1000 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (199/500 : ℝ) (109/250)) (hT : 2/5 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 1) : 0 < binaryParameterSlope n k (k+1) 1 T p := by
  apply slope_pos_of_margin (by omega) hk ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    (by linarith) _ hδ
  have h := mul_le_mul hT (show 3*(1-2*p) ≥ 48/125 by linarith only [hp.2])
    (by norm_num) (by linarith : 0 ≤ T)
  rw [tiltBase,ite_eq_left (by linarith only [hp.2])]
  linarith only [h]

end BerryEsseen

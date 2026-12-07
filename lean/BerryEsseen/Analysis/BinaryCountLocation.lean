module

public import BerryEsseen.Analysis.ScalarNormalizations

/-! # A signed test for an adjacent Bernoulli count

Across the lattice interval ending at displacement δ, the binomial CDF jumps
by one mass. Divide that mass and the Gaussian increment by the same
endpoint Gaussian density times the lattice spacing. The former is a
Stirling tilt. The latter is an average of an exponential whose linear
term integrates to (δ−1/3)/(2nv). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem small_exp_upper {n x e : ℝ} (hn : 40 ≤ n) (he : 400 ≤ e*n) (hx : |x| ≤ 20/n) :
    Real.exp x ≤ 1+x+e/n := by
  have hn0 : 0 < n := by linarith
  have hhalf : 20/n ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
  have ht := (exp_sub_one_sub_bounds ((le_abs_self x).trans (hx.trans hhalf))).2
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hsq
  have hsmall : (20/n)^2 ≤ e/n := by
    field_simp [hn0]
    linarith
  linarith

/-- Convert an absolute logarithmic tilt bound into a two-sided bound on
the density ratio. The quadratic price is paid on the upper side. -/
theorem binaryCountLocation_tilt_factor {n Z e ζ : ℝ} (hn : 40 ≤ n) (he : 400 ≤ e*n)
    (hZ : Z ≤ 20) (hζ : |ζ| ≤ Z/n) :
    1-Z/n ≤ Real.exp ζ ∧ Real.exp ζ ≤ 1+(Z+e)/n := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hζ
  have hs := small_exp_upper hn he (hζ.trans (div_le_div_of_nonneg_right hZ hn0.le))
  rw [add_div]
  exact ⟨by linarith only [hl,Real.add_one_le_exp ζ],by linarith only [hu,hs]⟩

/-- Apply the Stirling enclosure with radius |δ|+0.001. The additive margin
allows the underlying theorem, which requires positive radius, at δ = 0. -/
private theorem mass_tilt_of_box {N n k : ℕ} (hN : 0 < N) (hn : N ≤ n) (hk : k ≤ n)
    {l u p s b : ℝ} (hp : p ∈ Icc l u) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4)
    (hr : 0 < l-5/(N:ℝ)) (hu : u+5/(N:ℝ) < 1/2) (hNr : 1 < N*(l-5/(N:ℝ)))
    (hs : (1-2*(l-5/(N:ℝ)))/(2*((l-5/(N:ℝ))*(1-l))) ≤ s)
    (hb : s/1000 + 1/(12*((l-5/(N:ℝ))*(1-l))) +
        (1-2*(l-5/(N:ℝ)))*125/(6*N*((l-5/(N:ℝ))*(1-l))^2) ≤ b) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let v := p*(1-p)
    ∃ ζ : ℝ, Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt v * Real.exp (-δ^2/(2*n*v)+ζ) ∧
      |ζ| ≤ (s*|δ|+b)/(n:ℝ) := by
  let δ := (k:ℝ)-(n:ℝ)*p
  let Δ := |δ|+1/1000
  let r₀ := l-5/(N:ℝ)
  let r := l-Δ/(N:ℝ)
  let V := r₀*(1-l)
  let v₀ := r*(1-r)
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hΔ0 : 0 < Δ := by dsimp [Δ]; linarith [abs_nonneg δ]
  have hΔ : Δ ≤ 5 := by dsimp [Δ,δ]; linarith
  have hdiv := div_le_div_of_nonneg_right hΔ hNR.le
  have hrr : r₀ ≤ r := sub_le_sub_left hdiv l
  have hrl : r ≤ l := sub_le_self _ (div_nonneg hΔ0.le hNR.le)
  have hr' : 0 < r := hr.trans_le hrr
  have hlu := hp.1.trans hp.2
  have hl : l < 1/2 := by linarith only [hu,hlu,show 0 ≤ 5/(N:ℝ) by positivity]
  have hV : 0 < V := mul_pos hr (by linarith)
  have hv : V ≤ v₀ := mul_le_mul hrr (by linarith : 1-l ≤ 1-r) (by linarith) hr'.le
  have hw : 0 ≤ 1-2*r := by linarith
  have hw' : 1-2*r ≤ 1-2*r₀ := by linarith
  have hW := hw.trans hw'
  have hW' : 0 ≤ (1-2*r₀)*125 := by positivity
  obtain ⟨ζ,hm,hζ⟩ := sqrt_mul_bernoulliSumMass_stirling_tilt hN hn hk hp hΔ0 hr'
    (by linarith only [hu,hdiv]) (hNr.trans_le (mul_le_mul_of_nonneg_left hrr hNR.le))
    (show |(k:ℝ)-(n:ℝ)*p| ≤ Δ by dsimp [Δ,δ]; linarith)
  refine ⟨ζ,hm,hζ.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  change (1-2*r)*Δ/(2*v₀)+1/(12*v₀)+(1-2*r)*Δ^3/(6*N*v₀^2) ≤ s*|δ|+b
  change (1-2*r₀)/(2*V) ≤ s at hs
  change s/1000+1/(12*V)+(1-2*r₀)*125/(6*N*V^2) ≤ b at hb
  have h1 : (1-2*r)*Δ/(2*v₀) ≤ s*Δ := by
    rw [show (1-2*r)*Δ/(2*v₀) = ((1-2*r)/(2*v₀))*Δ by ring]
    apply mul_le_mul_of_nonneg_right _ hΔ0.le
    apply le_trans _ hs
    gcongr
  have h2 : 1/(12*v₀) ≤ 1/(12*V) := by gcongr
  have hpow : Δ^3 ≤ 125 := by linarith only [pow_le_pow_left₀ hΔ0.le hΔ 3]
  have h3 : (1-2*r)*Δ^3/(6*N*v₀^2) ≤ (1-2*r₀)*125/(6*N*V^2) := by gcongr
  dsimp only [Δ] at h1
  linarith only [h1,h2,h3,hb]

/-- Narrow-parameter Stirling tilt relative to the Gaussian density at the
same count. -/
theorem binaryCountLocation_mass_tilt {n k : ℕ} (hn : 6000000 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Icc (418/1000) (420/1000))
    (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let v := p*(1-p)
    ∃ ζ : ℝ, Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt v * Real.exp (-δ^2/(2*n*v)+ζ) ∧
      |ζ| ≤ ((7/20)*(|δ|+1))/(n:ℝ) := by
  simpa only [mul_add,mul_one] using mass_tilt_of_box (s := 7/20) (b := 7/20)
    (by decide) hn hk hp hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Wider-parameter Stirling tilt already available at n = 5000. -/
theorem binaryCountLocation_mass_tilt_from5000 {n k : ℕ} (hn : 5000 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Icc (19/50) (47/100))
    (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let v := p*(1-p)
    ∃ ζ : ℝ, Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt v * Real.exp (-δ^2/(2*n*v)+ζ) ∧
      |ζ| ≤ ((13/25)*|δ|+19/50)/(n:ℝ) := by
  apply mass_tilt_of_box (by decide) hn hk hp hδ <;> norm_num

private theorem gaussian_relative_step (h δ : ℝ) :
    gaussianCDF (δ/h) - gaussianCDF ((δ-1)/h) =
      (gaussianPDFReal 0 1 (δ/h)/h) *
        ∫ u in (0:ℝ)..1, Real.exp ((2*δ*u-u^2)/(2*h^2)) := by
  let E := fun u : ℝ => Real.exp ((2*δ*u-u^2)/(2*h^2))
  let c := gaussianPDFReal 0 1 (δ/h)/h
  have hd (u : ℝ) : HasDerivAt (fun z : ℝ => -gaussianCDF ((δ-z)/h)) (c*E u) u := by
    have ha : HasDerivAt (fun z : ℝ => (δ-z)/h) ((-1)/h) u := by
      simpa using ((hasDerivAt_id u).const_sub δ).div_const h
    apply (((hasDerivAt_gaussianCDF _).comp u ha).neg).congr_deriv
    dsimp [c,E]
    rw [gaussianPDFReal_std_eq ((δ-u)/h),gaussianPDFReal_std_eq (δ/h)]
    have he : -((δ-u)/h)^2/2 = -(δ/h)^2/2 + (2*δ*u-u^2)/(2*h^2) := by ring
    rw [he,Real.exp_add]
    ring
  have hi : IntervalIntegrable (fun u => c*E u) volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp [E]; fun_prop) _ _
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => hd u) hi
  rw [intervalIntegral.integral_const_mul] at H
  dsimp [c,E] at H
  linarith only [show gaussianCDF (δ/h) - gaussianCDF ((δ-1)/h) =
      -(gaussianCDF ((δ-1)/h)) - -gaussianCDF ((δ-0)/h) by simp; ring,H]

/-- The Gaussian increment across one full lattice interval has a signed first-order
term. The error is uniform on the four-count window. -/
theorem binaryCountLocation_gaussian_step {n v δ e : ℝ}
    (hn : 40 ≤ n) (hv : 9/40 ≤ v) (heps : 400 ≤ e*n) (hδ : |δ| ≤ 4) :
    let h := Real.sqrt (n*v)
    let c := gaussianPDFReal 0 1 (δ/h)/h
    let a := 1+(δ-1/3)/(2*n*v)
    let G := gaussianCDF (δ/h)-gaussianCDF ((δ-1)/h)
    c*a ≤ G ∧ G ≤ c*(a+e/n) := by
  let h := Real.sqrt (n*v)
  let c := gaussianPDFReal 0 1 (δ/h)/h
  let x := fun u : ℝ => (2*δ*u-u^2)/(2*n*v)
  let f := fun u : ℝ => 1+x u
  let E := fun u : ℝ => Real.exp (x u)
  let a := 1+(δ-1/3)/(2*n*v)
  have hn0 : 0 < n := by linarith
  have hv0 : 0 < v := by linarith
  have hh : 0 < h := Real.sqrt_pos.mpr (mul_pos hn0 hv0)
  have hc : 0 ≤ c := div_nonneg (gaussianPDFReal_nonneg _ _ _) hh.le
  have hs : h^2 = n*v := Real.sq_sqrt (mul_pos hn0 hv0).le
  have hG := gaussian_relative_step h δ
  rw [hs] at hG
  have hG' : gaussianCDF (δ/h)-gaussianCDF ((δ-1)/h) = c*∫ u in (0:ℝ)..1, E u := by
    simpa only [c,E,x,mul_assoc] using hG
  have hint {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable _ _
  have hf := hint (g := f) (by dsimp [f,x]; fun_prop)
  have hE := hint (g := E) (by dsimp [E,x]; fun_prop)
  have hfc := hint (g := fun u => f u+e/n) (by dsimp [f,x]; fun_prop)
  have hpoly : (∫ u in (0:ℝ)..1, f u) = a := by
    let F := fun u : ℝ => u+(δ*u^2-u^3/3)/(2*n*v)
    have hder (u : ℝ) : HasDerivAt F (f u) u := by
      dsimp [F,f,x]
      convert (hasDerivAt_id u).add (((((hasDerivAt_id u).pow 2).const_mul δ).sub
        (((hasDerivAt_id u).pow 3).div_const 3)).div_const (2*n*v)) using 1
      · funext z; rfl
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) hf]
    dsimp [F,a]; ring
  have hpoly' : (∫ u in (0:ℝ)..1, (f u+e/n)) = a+e/n := by
    rw [intervalIntegral.integral_add hf (intervalIntegrable_const),hpoly,intervalIntegral.integral_const]
    simp
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : E u ≤ f u + e/n := by
    apply small_exp_upper hn heps
    dsimp [x]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*n*v)]
    apply (div_le_iff₀ (by positivity)).mpr
    have hden : 20/n*(2*n*v) = 40*v := by field_simp; ring
    rw [hden]
    have hu2 : u^2 ≤ 1 := by nlinarith only [sq_le_sq₀ hu.1 zero_le_one |>.mpr hu.2]
    have hdu : |δ*u| ≤ 4 := by
      rw [abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_right hδ hu.1).trans (by linarith only [hu.2])
    obtain ⟨hlo,hhi⟩ := abs_le.mp hdu
    exact abs_le.mpr ⟨by linarith only [hlo,hu2,hv],by linarith only [hhi,sq_nonneg u,hv]⟩
  change c*a ≤ _ ∧ _ ≤ c*(a+e/n)
  rw [hG']
  constructor
  · apply mul_le_mul_of_nonneg_left _ hc
    rw [← hpoly]
    exact intervalIntegral.integral_mono_on zero_le_one hf hE fun u _ => by
      dsimp [f,E]; linarith only [Real.add_one_le_exp (x u)]
  · apply mul_le_mul_of_nonneg_left _ hc
    rw [← hpoly']
    exact intervalIntegral.integral_mono_on zero_le_one hE hfc he

/-- Express the Stirling tilt in terms of the Gaussian density at k itself. -/
theorem binaryCountLocation_scaled_mass_of_tilt {n k : ℕ} {p ζ : ℝ}
    (hv : 0 < p*(1-p))
    (hm : Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt (p*(1-p)) *
        Real.exp (-((k:ℝ)-n*p)^2/(2*n*(p*(1-p)))+ζ)) :
    Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 (bernoulliSumAtom p n k) / Real.sqrt (p*(1-p))*Real.exp ζ := by
  rw [hm,gaussianPDFReal_std_eq (bernoulliSumAtom p n k),Real.exp_add]
  have he : -(bernoulliSumAtom p n k)^2/2 = -((k:ℝ)-n*p)^2/(2*n*(p*(1-p))) := by
    rw [bernoulliSumAtom,div_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hv.le),
      show 2*(n:ℝ)*(p*(1-p)) = ((n:ℝ)*(p*(1-p)))*2 by ring]
    simp only [← div_div,neg_div]
  rw [he]
  ring

/-- Compare a Stirling tilt with the integrated Gaussian tilt. After
cancelling the positive density and lattice spacing, it is enough to compare
the signed integrated linear term with twice the variance times Z+e. -/
private theorem compare_tilts {n k : ℕ} {p Z e ζ : ℝ}
    (hn : 40 ≤ (n:ℝ)) (hv : 9/40 ≤ p*(1-p)) (he : 400 ≤ e*n)
    (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4) (hZ : Z ≤ 20)
    (hm : Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 0 / Real.sqrt (p*(1-p)) *
        Real.exp (-((k:ℝ)-n*p)^2/(2*n*(p*(1-p)))+ζ))
    (hζ : |ζ| ≤ Z/(n:ℝ)) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let v := p*(1-p)
    let h := Real.sqrt ((n:ℝ)*v)
    let G := gaussianCDF (δ/h)-gaussianCDF ((δ-1)/h)
    ((Z+e)*(2*v) < δ-1/3 → bernoulliSumMass p n k < G) ∧
      (δ-1/3 < -(Z+e)*(2*v) → G < bernoulliSumMass p n k) := by
  let v := p*(1-p)
  let h := Real.sqrt ((n:ℝ)*v)
  let δ := (k:ℝ)-(n:ℝ)*p
  let c := gaussianPDFReal 0 1 (δ/h)/h
  have hn0 : 0 < (n:ℝ) := by linarith
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hh : 0 < h := Real.sqrt_pos.mpr (mul_pos hn0 hv0)
  have hn_s := Real.sqrt_pos.mpr hn0
  have hv_s := Real.sqrt_pos.mpr hv0
  have hc : 0 < c := div_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) hh
  have hm' : bernoulliSumMass p n k = c * Real.exp ζ := by
    apply (mul_right_inj' hn_s.ne').mp
    rw [binaryCountLocation_scaled_mass_of_tilt hv0 hm]
    change gaussianPDFReal 0 1 (δ/h) / Real.sqrt v * Real.exp ζ = _
    dsimp only [c,h]
    rw [Real.sqrt_mul hn0.le]
    field_simp
  have hg := binaryCountLocation_gaussian_step (δ := δ) hn hv he hδ
  change c*(1+(δ-1/3)/(2*n*v)) ≤ _ ∧ _ ≤ c*(1+(δ-1/3)/(2*n*v)+e/n) at hg
  have hsmall := small_exp_upper hn he (hζ.trans (div_le_div_of_nonneg_right hZ hn0.le))
  obtain ⟨hlo,hhi⟩ := abs_le.mp hζ
  change ((Z+e)*(2*v) < δ-1/3 → _ < _) ∧ (δ-1/3 < -(Z+e)*(2*v) → _ < _)
  rw [hm']
  constructor
  · intro hi
    apply lt_of_lt_of_le _ hg.1
    apply (mul_lt_mul_iff_right₀ hc).mpr
    apply hsmall.trans_lt
    have hless : (Z+e)/n < (δ-1/3)/(2*n*v) := by
      rwa [show 2*(n:ℝ)*v = (2*v)*n by ring, ← div_div,div_lt_div_iff_of_pos_right hn0,lt_div_iff₀ (by positivity)]
    linarith only [hhi,hless,add_div Z e (n:ℝ)]
  · intro hi
    apply lt_of_le_of_lt hg.2
    apply (mul_lt_mul_iff_right₀ hc).mpr
    apply lt_of_lt_of_le _ (by linarith only [Real.add_one_le_exp ζ] : 1+ζ ≤ Real.exp ζ)
    have hless : (δ-1/3)/(2*n*v) < -(Z+e)/(n:ℝ) := by
      rwa [show 2*(n:ℝ)*v = (2*v)*n by ring, ← div_div,div_lt_div_iff_of_pos_right hn0,div_lt_iff₀ (by positivity)]
    linarith only [hlo,hless,show -(Z+e)/(n:ℝ) = -(Z/n)-e/n by ring]

/-- Signs of mass minus preceding Gaussian increment in the narrow parameter
interval. -/
theorem binaryCountLocation_mass_vs_gaussian {n k : ℕ} (hn : 6000000 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Icc (418/1000) (420/1000))
    (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let h := Real.sqrt ((n:ℝ)*(p*(1-p)))
    let G := gaussianCDF (δ/h)-gaussianCDF ((δ-1)/h)
    (13/20 ≤ δ → bernoulliSumMass p n k < G) ∧
      (δ ≤ 1/10 → G < bernoulliSumMass p n k) := by
  let δ := (k:ℝ)-(n:ℝ)*p
  change |δ| ≤ 4 at hδ
  have hn' : (6000000:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 9/40 ≤ p*(1-p) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have hv' : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  obtain ⟨ζ,hm,hζ⟩ := binaryCountLocation_mass_tilt hn hk hp hδ
  have hc := compare_tilts (e := 1/100) (Z := (7/20)*(|δ|+1))
    (by linarith) hv (by linarith) hδ (by linarith) hm hζ
  have hscale := mul_le_mul_of_nonneg_right hv'
    (show 0 ≤ (7/20)*(|δ|+1)+1/100 by positivity)
  constructor
  · intro hi
    apply hc.1
    change 13/20 ≤ δ at hi
    change _ < δ-1/3
    rw [abs_of_nonneg (by linarith : 0 ≤ δ)] at hscale ⊢
    linarith only [hscale,hi]
  · intro hi
    apply hc.2
    change δ ≤ 1/10 at hi
    change δ-1/3 < _
    rcases le_total δ 0 with h | h
    · rw [abs_of_nonpos h] at hscale ⊢
      linarith only [hscale,h]
    · rw [abs_of_nonneg h] at hscale ⊢
      linarith only [hscale,hi]

/-- Wider-parameter signs, requiring only the acquisition range n ≥ 5000. -/
theorem binaryCountLocation_mass_vs_gaussian_from5000 {n k : ℕ} (hn : 5000 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Icc (19/50) (47/100))
    (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 4) :
    let δ := (k:ℝ)-(n:ℝ)*p
    let h := Real.sqrt ((n:ℝ)*(p*(1-p)))
    let G := gaussianCDF (δ/h)-gaussianCDF ((δ-1)/h)
    (4/5 ≤ δ → bernoulliSumMass p n k < G) ∧
      (δ ≤ 1/20 → G < bernoulliSumMass p n k) := by
  let δ := (k:ℝ)-(n:ℝ)*p
  change |δ| ≤ 4 at hδ
  have hn' : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 9/40 ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 31/50-p by linarith [hp.2])]
  have hv' : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  obtain ⟨ζ,hm,hζ⟩ := binaryCountLocation_mass_tilt_from5000 hn hk hp hδ
  have hc := compare_tilts (e := 2/25) (Z := (13/25)*|δ|+19/50)
    (by linarith) hv (by linarith) hδ (by linarith) hm hζ
  have hscale := mul_le_mul_of_nonneg_right hv'
    (show 0 ≤ (13/25)*|δ|+19/50+2/25 by positivity)
  constructor
  · intro hi
    apply hc.1
    change 4/5 ≤ δ at hi
    change _ < δ-1/3
    rw [abs_of_nonneg (by linarith : 0 ≤ δ)] at hscale ⊢
    linarith only [hscale,hi]
  · intro hi
    apply hc.2
    change δ ≤ 1/20 at hi
    change δ-1/3 < _
    rcases le_total δ 0 with h | h
    · rw [abs_of_nonpos h] at hscale ⊢
      linarith only [hscale,h]
    · rw [abs_of_nonneg h] at hscale ⊢
      linarith only [hscale,hi]

end BerryEsseen

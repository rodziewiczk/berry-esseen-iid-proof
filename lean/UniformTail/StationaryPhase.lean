module

public import BerryEsseen.Analysis.Floor47CentralBinaryStationary
public import BerryEsseen.Analysis.BinomialSecondOrder
public import BerryEsseen.Analysis.GaussianPhase
import all BerryEsseen.Analysis.BinaryCountLocationStationary

/-! Stationarity confines a nearly central binomial jump to a shorter negative
displacement interval. The signed Stirling argument below is taken from
BerryEsseen/Assembly/CentralLargeBinomial.lean at upstream commit 72e46fb.
Only its scalar lemmas through the sample-size 396 estimate are used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set BerryEsseen
namespace Sharp.UniformTail.Stationary

private def centralLogTilt (n k : ℕ) (p : ℝ) : ℝ :=
  Real.log (n.choose k : ℝ) + k * Real.log p + ((n:ℝ)-k) * Real.log (1-p) +
  (Real.log (2*Real.pi) + Real.log (n:ℝ) + Real.log p + Real.log (1-p))/2 +
  ((k:ℝ)-n*p)^2/(2*n*(p*(1-p)))

private theorem centralLogTilt_mass {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 (bernoulliSumAtom p n k)/Real.sqrt (p*(1-p))*
        Real.exp (centralLogTilt n k p) := by
  apply binaryCountLocation_scaled_mass_of_tilt (mul_pos hp.1 (sub_pos.mpr hp.2))
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ppos := hp.1
  have qpos := sub_pos.mpr hp.2
  have hπ : 0 < 2*Real.pi := by positivity
  have hv := mul_pos ppos qpos
  rw [bernoulliSumMass, gaussianPDFReal_zero_eq]
  apply Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (Real.sqrt_pos.mpr hnr).ne' (by positivity),
    Real.log_mul (mul_ne_zero hc.ne' (pow_ne_zero _ ppos.ne')) (pow_ne_zero _ qpos.ne'),
    Real.log_mul hc.ne' (pow_ne_zero _ ppos.ne'), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity)
      (Real.sqrt_pos.mpr hv).ne', Real.log_div one_ne_zero (Real.sqrt_pos.mpr hπ).ne',
    Real.log_exp, Real.log_one, Real.log_sqrt hnr.le, Real.log_sqrt hπ.le, Real.log_sqrt hv.le,
    Real.log_mul ppos.ne' qpos.ne', Nat.cast_sub hk, centralLogTilt]
  ring

private theorem centralLogTilt_at_mean {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    centralLogTilt n k ((k:ℝ)/n) =
      stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder (n-k) := by
  have kn : k ≤ n := hkn.le
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hmr : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < (n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos kn)
  have hf (a : ℕ) : (a.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
  have hc' : Real.log (n.choose k:ℝ) = Real.log (n.factorial:ℝ) -
      Real.log (k.factorial:ℝ) - Real.log ((n-k).factorial:ℝ) := by
    have eq : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial kn
    have e := congrArg Real.log eq
    rw [Real.log_mul (mul_ne_zero hc.ne' (hf _)) (hf _),Real.log_mul hc.ne' (hf _)] at e
    linarith only [e]
  have frac : 1-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by rw [Nat.cast_sub kn]; field_simp
  have center : (k:ℝ)-(n:ℝ)*((k:ℝ)/n)  = 0 := by field_simp; ring
  have hπ : 2*Real.pi ≠ 0 := by positivity
  rw [centralLogTilt, center, frac, hc', Real.log_div hkr.ne' hn.ne',
    Real.log_div hmr.ne' hn.ne', stirlingLogRemainder, stirlingLogRemainder, stirlingLogRemainder,
    Real.log_mul hπ hn.ne', Real.log_mul hπ hkr.ne', Real.log_mul hπ hmr.ne',
    Nat.cast_sub kn]
  ring

private theorem centralLogTilt_deriv {n k : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (centralLogTilt n k)
      ((1-2*p)/(2*(p*(1-p))) * (1-((k:ℝ)-n*p)^2/((n:ℝ)*(p*(1-p))))) p := by
  have ppos := hp.1
  have qpos := sub_pos.mpr hp.2
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have dq := (hasDerivAt_id p).const_sub (1:ℝ)
  have dlp := Real.hasDerivAt_log ppos.ne'
  have dlq := dq.log qpos.ne'
  have dd := ((hasDerivAt_id p).const_mul (n:ℝ)).const_sub (k:ℝ)
  have dv := (hasDerivAt_id p).mul dq
  have h := ((((hasDerivAt_const p (Real.log (n.choose k:ℝ))).add
    (dlp.const_mul (k:ℝ))).add (dlq.const_mul ((n:ℝ)-k))).add
    ((((hasDerivAt_const p (Real.log (2*Real.pi)+Real.log (n:ℝ))).add dlp).add dlq).div_const 2))
  apply (h.add ((dd.pow 2).div (dv.const_mul (2*(n:ℝ))) (by dsimp; positivity))).congr_deriv
  dsimp
  field_simp [hnr.ne',ppos.ne',qpos.ne']
  ring

private theorem signedRobbins {n k : ℕ} (hn : 396 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hr : (k:ℝ)/n ∈ Icc (239/625:ℝ) (442/1000)) :
    (n:ℝ)*centralLogTilt n k ((k:ℝ)/n) ∈ Icc (-29/100:ℝ) (-23/100) := by
  have hN : (396:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n:ℝ) := by linarith
  have hm : 0 < n-k := by omega
  have km := (le_div_iff₀ hnr).mp hr.1
  have kM := (div_le_iff₀ hnr).mp hr.2
  have sub := Nat.cast_sub (R := ℝ) hkn.le
  have lower (a : ℕ) (ha : 0 < a) (x : ℝ) (hh : x*(12*(a:ℝ)+1) ≤ n) :
      x ≤ n*stirlingLogRemainder a := by
    have ht := mul_le_mul_of_nonneg_left (stirlingLogRemainder_ge ha) hnr.le
    rw [mul_one_div] at ht
    exact ((le_div_iff₀ (by positivity)).mpr hh).trans ht
  have upper (a : ℕ) (ha : 0 < a) (x : ℝ) (hh : (n:ℝ) ≤ x*(12*(a:ℝ))) :
      n*stirlingLogRemainder a ≤ x := by
    have ha' := Nat.cast_pos (α := ℝ).mpr ha
    have ht := mul_le_mul_of_nonneg_left (stirlingLogRemainder_le ha) hnr.le
    rw [mul_one_div] at ht
    exact ht.trans ((div_le_iff₀ (by positivity)).mpr hh)
  have hn₀ : 0 < n := by omega
  rw [centralLogTilt_at_mean hk hkn]
  constructor
  · linarith only [lower n hn₀ (83/1000) (by linarith only [hN]),
      upper k hk (218/1000) (by linarith only [km,hN]),
      upper (n-k) hm (150/1000) (by linarith only [kM,sub,hN])]
  · linarith only [upper n hn₀ (84/1000) (by linarith only [hN]),
      lower k hk (188/1000) (by linarith only [kM,hN]),
      lower (n-k) hm (134/1000) (by linarith only [km,sub,hN])]

/-- On a floor phase d, the order-one part of n times the log correction
is negative. The derivative controls the small change from p = k/n. -/
private theorem signedFloorTilt {n k : ℕ} (hn : 396 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (442/1000)) (hd : (n:ℝ)*p-k ∈ Ioc 0 (63/100)) :
    let d := (n:ℝ)*p-k
    (n:ℝ)*centralLogTilt n k p ∈ Icc (-29/100+(2*(1-2*p)-3/1000)*d) (-23/100+(2*(1-2*p)+4/100)*d) := by
  dsimp only
  let r := (k:ℝ)/n
  let d := (n:ℝ)*p-k
  have hN : (396:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n:ℝ) := by linarith only [hN]
  have hnr' : 0 < n := by omega
  have dr : (n:ℝ)*(p-r) = d := by dsimp [d,r]; field_simp
  have de : d ∈ Ioc (0:ℝ) (63/100) := hd
  have rp : r < p := by nlinarith only [dr,de.1,hnr]
  have rmin : 239/625 ≤ r := by
    have hsplit : d ≤ (n:ℝ)*(1/625) := by linarith only [de.2,hN]
    by_contra! bad
    have hpr : 1/625 < p-r := by linarith only [bad,hp.1]
    linarith only [mul_lt_mul_of_pos_left hpr hnr,dr,hsplit]
  have kr : 0 < k := Nat.cast_pos.mp (show 0 < (k:ℝ) by
    have := (le_div_iff₀ hnr).mp rmin
    linarith only [this,hN])
  have kn : k < n := Nat.cast_lt.mp (show (k:ℝ)<n by
    have := (div_lt_iff₀ hnr).mp (show r < 1 by linarith only [rp,hp.2])
    linarith only [this])
  have c0 := signedRobbins hn kr kn ⟨rmin,rp.le.trans hp.2⟩
  change (n:ℝ)*centralLogTilt n k r ∈ _ at c0
  let V (x : ℝ) := x*(1-x)
  let S (x : ℝ) := (1-2*x)/(2*V x)*(1-((k:ℝ)-n*x)^2/((n:ℝ)*V x))
  have HD (x : ℝ) (hx : x ∈ Icc r p) : HasDerivAt (centralLogTilt n k) (S x) x :=
    centralLogTilt_deriv hnr' ⟨by linarith only [rmin,hx.1],by linarith only [hp.2,hx.2]⟩
  obtain ⟨x,hx,slope⟩ := exists_hasDerivAt_eq_slope _ S rp
    (fun y hy => (HD _ hy).continuousAt.continuousWithinAt) (fun y hy => HD y ⟨hy.1.le,hy.2.le⟩)
  have hx₀ : 239/625 ≤ x := rmin.trans hx.1.le
  have hx₁ : x ≤ 442/1000 := hx.2.le.trans hp.2
  have vmin : 236/1000 ≤ V x := by
    have ht := mul_one_sub_mono_Iic_half hx₀ (by linarith only [hx₁] : x ≤ 1/2)
    dsimp [V]; linarith only [ht]
  have vmax : V x ≤ 1/4 := by dsimp [V]; nlinarith only [sq_nonneg (x-1/2)]
  have vpos : 0 < V x := by linarith only [vmin]
  have dist : p-x ≤ 1/625 := by
    by_contra! far
    have gap : 1/625 < p-r := by linarith only [far,hx.1]
    linarith only [mul_lt_mul_of_pos_left gap hnr,dr,de.2,hN]
  have w : (1-2*x)/(2*V x) ∈ Icc (2*(1-2*p)) (2*(1-2*p)+4/100) := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right vmax (by linarith only [hp.2] : 0 ≤ 1-2*p),hx.2.le]
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right vmin
        (by linarith only [hp.2] : 0 ≤ 2*(1-2*p)+4/100),hp.1,dist]
  have kprod : (n:ℝ)*r = k := by dsimp [r]; field_simp
  have dist0 : 0 ≤ (n:ℝ)*x-k := by linarith only [mul_le_mul_of_nonneg_left hx.1.le hnr.le,kprod]
  have dist1 : (n:ℝ)*x-k ≤ 63/100 := by
    dsimp only [d] at de
    linarith only [mul_le_mul_of_nonneg_left hx.2.le hnr.le,de.2]
  have sqdist : ((k:ℝ)-n*x)^2 ≤ (63/100:ℝ)^2 := by
    have he := pow_le_pow_left₀ dist0 dist1 2
    nlinarith only [he]
  have err : ((k:ℝ)-n*x)^2/((n:ℝ)*V x) ≤ 43/10000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sqdist,mul_le_mul hN vmin (by norm_num) hnr.le]
  have err₀ : 0 ≤ ((k:ℝ)-n*x)^2/((n:ℝ)*V x) := by positivity
  have scale : S x ∈ Icc (2*(1-2*p)-3/1000) (2*(1-2*p)+4/100) := by
    constructor
    · have b := mul_le_mul w.1 (show 9957/10000 ≤ 1-((k:ℝ)-n*x)^2/((n:ℝ)*V x) by linarith only [err])
        (by norm_num) (by linarith only [w.1,hp.2])
      dsimp [S]; linarith only [b,hp.1]
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ err₀) (by linarith only [w.1,hp.2])).trans (by simpa using w.2)
  have diff := (eq_div_iff (sub_pos.mpr rp).ne').mp slope
  have prod : (n:ℝ)*centralLogTilt n k p = (n:ℝ)*centralLogTilt n k r+S x*d := by
    rw [← dr]; linear_combination - (n:ℝ)*diff
  change (n:ℝ)*centralLogTilt n k p ∈ Icc (-29/100+(2*(1-2*p)-3/1000)*d) (-23/100+(2*(1-2*p)+4/100)*d)
  rw [prod]; constructor
  · linarith only [c0.1,mul_le_mul_of_nonneg_right scale.1 de.1.le]
  · linarith only [c0.2,mul_le_mul_of_nonneg_right scale.2 de.1.le]

private theorem stationaryFloorInequalities {n k : ℕ} (hn : 396 ≤ n) (hk : k < n) {p T : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (442/1000)) (hd : (n:ℝ)*p-k ∈ Ioc 0 (63/100)) (hT : 0 ≤ T)
    (station : binaryParameterSlope n k (k+1) 1 T p = 0) :
    let d := (n:ℝ)*p-k
    let w := (1-2*p)/(2*(p*(1-p)))
    229/1000+(5/2)*T*(w+(1-2*p)) ≤ d*(2*(1-2*p)+4/100+(1001/1000)/(1-p)+w) ∧
    d*(2*(1-2*p)-3/1000+(999/1000)/(1-p)+w) ≤ 29/100+(100/39)*T*(w+(1-2*p)) := by
  let d := (n:ℝ)*p-k
  let v := p*(1-p)
  let w := (1-2*p)/(2*v)
  let z := centralLogTilt n k p
  let E := Real.exp z
  let a := bernoulliSumAtom p n k
  let f := gaussianPDFReal 0 1 a
  have hN : (396:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : 0 < (n:ℝ) := by linarith only [hN]
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have qpos := sub_pos.mpr hpI.2
  have de : d ∈ Ioc (0:ℝ) (63/100) := hd
  have vmin : 236/1000 ≤ v := by
    have h := mul_one_sub_mono_Iic_half hp.1 (by linarith only [hp.2] : p ≤ 1/2)
    dsimp [v]; linarith only [h]
  have vpos : 0 < v := by linarith only [vmin]
  have wnn : 0 ≤ w := div_nonneg (by linarith only [hp.2]) (by positivity)
  have zI := signedFloorTilt hn hp hd
  change (n:ℝ)*z ∈ Icc (-29/100+(2*(1-2*p)-3/1000)*d) (-23/100+(2*(1-2*p)+4/100)*d) at zI
  have zsmall : |z| ≤ (29/100)/(n:ℝ) := by
    rw [le_div_iff₀ hnr,← abs_of_pos hnr,←abs_mul, abs_le]
    constructor
    · linarith only [zI.1,mul_nonneg (by linarith only [hp.2] : 0 ≤ 2*(1-2*p)-3/1000) de.1.le]
    · linarith only [zI.2,mul_le_mul_of_nonneg_right
        (by linarith only [hp.1] : 2*(1-2*p)+4/100 ≤ 51/100) de.1.le,de.2]
  have ztiny : |z| ≤ 1/1350 := zsmall.trans ((div_le_iff₀ hnr).mpr (by linarith only [hN]))
  have zres : z^2*(n:ℝ) ≤ 1/1000 := by
    have h := mul_le_mul ztiny ((le_div_iff₀ hnr).mp zsmall)
      (mul_nonneg (abs_nonneg z) hnr.le) (by norm_num)
    rw [←mul_assoc, ←sq, sq_abs] at h
    linarith only [h]
  have expo := (exp_sub_one_sub_bounds (by linarith only [le_abs_self z,ztiny] : z ≤ 1/2)).2
  have en : (n:ℝ)*(1-E) ∈ Icc (229/1000-(2*(1-2*p)+4/100)*d) (29/100-(2*(1-2*p)-3/1000)*d) := by
    dsimp only [E]; constructor
    · linarith only [mul_le_mul_of_nonneg_left expo hnr.le,zres,zI.2]
    · linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hnr.le,zI.1]
  have eI : E ∈ Icc (999/1000:ℝ) (1001/1000) := by
    constructor
    · linarith only [Real.add_one_le_exp z,neg_le_abs z,ztiny]
    · by_contra! bad
      have hi := mul_lt_mul_of_pos_left (show 1-E < -(1/1000) by linarith only [bad]) hnr
      linarith only [hi,en.1,de.2,hN,mul_le_mul_of_nonneg_right
        (by linarith only [hp.1] : 2*(1-2*p)+4/100 ≤ 51/100) de.1.le]
  have hden : (48/5:ℝ) ≤ Real.sqrt ((n:ℝ)*v) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [mul_le_mul hN vmin (by norm_num) hnr.le]
  have ha : |a| ≤ 66/1000 := by
    change |((k:ℝ)-n*p)/Real.sqrt ((n:ℝ)*v)| ≤ _
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos (by dsimp [d] at de; linarith only [de.1])]
    apply (div_le_iff₀ (by linarith only [hden])).mpr
    dsimp only [d] at de; linarith only [de.2,hden]
  have fd := gaussianPDFReal_bounds_of_abs_le ha
  have fI : f ∈ Icc (39/100:ℝ) (2/5) := by
    refine ⟨?_,fd.2.trans gaussianPDFReal_zero_lt_two_fifths.le⟩
    apply le_trans _ fd.1
    rw [gaussianPDFReal_std_eq]
    have ha₀ := Real.add_one_le_exp (-((66/1000:ℝ)^2)/2)
    have h := mul_le_mul (show 398/1000 ≤ gaussianPDFReal 0 1 0 by linarith only [certConstPhi0_lower])
      ha₀ (by norm_num) (gaussianPDFReal_nonneg _ _ _)
    linarith only [h]
  have hf : 0 < f := by linarith only [fI.1]
  have m := centralLogTilt_mass (by omega : 0<n) hk.le hpI
  have stat := scaled_slope_identity (T:=T) hk hpI m
  dsimp only at stat
  rw [station,zero_mul] at stat
  change 0 = f*((n:ℝ)*(1-E)+((k:ℝ)-n*p)/(1-p)*E+((k:ℝ)-n*p)*(1-2*p)/(2*v))+
      T*((1+2*v)*(1-2*p)/(2*v)) at stat
  have A : (1+2*v)*(1-2*p)/(2*v) = w+(1-2*p) := by dsimp only [w]; field_simp
  have pay : 0 ≤ T*(w+(1-2*p)) := mul_nonneg hT (by linarith only [wnn,hp.2])
  have eq : d*(E/(1-p)+w) = (n:ℝ)*(1-E)+T*(w+(1-2*p))/f := by
    apply (mul_right_cancel₀ hf.ne')
    rw [add_mul,div_mul_cancel₀ _ hf.ne']
    rw [A] at stat; dsimp only [d,w] at stat ⊢
    linear_combination stat
  have lo : (5/2)*T*(w+(1-2*p)) ≤ T*(w+(1-2*p))/f := by
    apply (le_div_iff₀ hf).mpr
    linarith only [mul_le_mul_of_nonneg_left fI.2 pay]
  have hi : T*(w+(1-2*p))/f ≤ (100/39)*T*(w+(1-2*p)) := by
    apply (div_le_iff₀ hf).mpr
    linarith only [mul_le_mul_of_nonneg_left fI.1 pay]
  change _ ≤ d*(_+_+w) ∧ d*(_+_+w) ≤ _
  refine ⟨?_,?_⟩
  · linarith only [en.1, lo, eq, mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right eI.2 qpos.le) de.1.le]
  · linarith only [en.2, hi, eq, mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right eI.1 qpos.le) de.1.le]

private theorem window_of_box {n k : ℕ} (hn : 396 ≤ n) (hk : k < n) {p T : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (442/1000)) (hd : (n:ℝ)*p-k ∈ Ioc 0 (63/100))
    (hT : T ∈ Icc (4097/10000:ℝ) (167/400)) (stat : binaryParameterSlope n k (k+1) 1 T p = 0)
    {l u a b L U : ℝ} (hcell : p ∈ Icc l u) (hu : u ≤ 442/1000) (ha : 0 ≤ a)
    (hw : (1-2*p)/(2*(p*(1-p))) ∈ Icc a b)
    (hL : L*(2*(1-2*l)+4/100+(1001/1000)/(1-u)+b) < 229/1000+(5/2)*(4097/10000)*(a+1-2*u))
    (hU : 29/100+(100/39)*(167/400)*(b+1-2*l) < U*(2*(1-2*u)-3/1000+(999/1000)/(1-l)+a)) :
    (n:ℝ)*p-k ∈ Ioo L U := by
  let d := (n:ℝ)*p-k
  let w := (1-2*p)/(2*(p*(1-p)))
  have h := stationaryFloorInequalities hn hk hp hd (by linarith only [hT.1]) stat
  change _ ≤ d*(_+_+w) ∧ d*(_+_+w) ≤ _ at h
  change w ∈ Icc a b at hw
  have lowerPos : 0 ≤ 2*(1-2*u)-3/1000 := by linarith only [hu]
  have upperPos : 0 ≤ 2*(1-2*l)+4/100 := by linarith only [hu,hcell.1,hcell.2]
  have qmin : 0 < 1-u := by linarith only [hu]
  have qmid : 0 < 1-p := by linarith only [hu,hcell.2]
  have qmax : 0 < 1-l := by linarith only [qmid,hcell.1]
  have tlo := mul_le_mul hT.1 (show a+1-2*u ≤ w+(1-2*p) by linarith only [hw.1,hcell.2])
    (by linarith only [hu,ha]) (by linarith only [hT.1])
  have thi := mul_le_mul hT.2 (show w+(1-2*p) ≤ b+1-2*l by linarith only [hw.2,hcell.1])
    (by linarith only [hu,ha,hw.1,hcell.2]) (by norm_num)
  have d1 : (1001/1000)/(1-p) ≤ (1001/1000)/(1-u) :=
    div_le_div_of_nonneg_left (by norm_num) qmin (by linarith only [hcell.2])
  have d2 : (999/1000)/(1-l) ≤ (999/1000)/(1-p) :=
    div_le_div_of_nonneg_left (by norm_num) qmid (by linarith only [hcell.1])
  have cf : 0 ≤ 2*(1-2*l)+4/100+(1001/1000)/(1-u)+b := by
    have hb := ha.trans (hw.1.trans hw.2); positivity
  have cg : 0 ≤ 2*(1-2*u)-3/1000+(999/1000)/(1-l)+a := by positivity
  constructor
  · by_contra! small
    have upper := mul_le_mul_of_nonneg_left (show 2*(1-2*p)+4/100+(1001/1000)/(1-p)+w ≤
        2*(1-2*l)+4/100+(1001/1000)/(1-u)+b by linarith only [d1,hw.2,hcell.1]) hd.1.le
    linarith only [h.1,tlo,hL,upper,mul_le_mul_of_nonneg_right small cf]
  · by_contra! big
    have lower := mul_le_mul_of_nonneg_left (show 2*(1-2*u)-3/1000+(999/1000)/(1-l)+a ≤
        2*(1-2*p)-3/1000+(999/1000)/(1-p)+w by linarith only [d2,hw.1,hcell.2]) hd.1.le
    linarith only [h.2,thi,hU,lower,mul_le_mul_of_nonneg_right big cg]

private theorem finite_stationary_phase_cell {n k : ℕ} (hn : 396 ≤ n) (hk : k < n) {p T : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (442/1000)) (hd : (n:ℝ)*p-k ∈ Ioc 0 (63/100))
    (hT : T ∈ Icc (4097/10000:ℝ) (167/400)) (stat : binaryParameterSlope n k (k+1) 1 T p = 0)
    {L U : ℝ} (l u : ℝ) (hcell : p ∈ Icc l u) (hl : 384/1000 ≤ l) (hu : u ≤ 442/1000)
      (hL : L*(2*(1-2*l)+4/100+(1001/1000)/(1-u)+(1-2*l)/(2*(l*(1-l)))) <
        229/1000+(5/2)*(4097/10000)*(2*(1-2*u)+1-2*u))
      (hU : 29/100+(100/39)*(167/400)*((1-2*l)/(2*(l*(1-l)))+1-2*l) <
        U*(2*(1-2*u)-3/1000+(999/1000)/(1-l)+2*(1-2*u))) :
      (n:ℝ)*p-k ∈ Ioo L U := by
  have vp := mul_one_sub_pos_of_mem_Ioo (show p ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
  have vl := mul_one_sub_pos_of_mem_Ioo (show l ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith only [hl],by linarith only [hcell.1,hp.2]⟩)
  have vmax : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  apply window_of_box hn hk hp hd hT stat hcell hu (by linarith only [hu]) _ hL hU
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hcell.2,mul_le_mul_of_nonneg_right vmax (by linarith only [hu] : 0 ≤ 1-2*u)]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have mono := mul_one_sub_mono_Iic_half hcell.1 (by linarith only [hp.2] : p ≤ 1/2)
    nlinarith only [mul_le_mul_of_nonneg_left mono (by linarith only [hp.2,hcell.1] : 0 ≤ 1-2*l),
      mul_le_mul_of_nonneg_right hcell.1 vl.le]

/-- For a stationary candidate of sharp score in the indicated probability band,
the floor count has a uniformly narrow displacement from the mean. The four probability
subintervals bound both the log-tilt derivative and the stationarity equation. -/
theorem finiteBinomial_stationary_phase_from_396 {n k : ℕ} (hn : 396 ≤ n) (hk : k < n) {p T : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (442/1000)) (hd : (n:ℝ)*p-k ∈ Ioc 0 (63/100))
    (hT : T ∈ Icc (4097/10000:ℝ) (167/400)) (stat : binaryParameterSlope n k (k+1) 1 T p = 0) :
    (n:ℝ)*p-k ∈ Ioo (238/1000:ℝ) (445/1000) := by
  by_cases h₁ : p ≤ 390/1000
  · exact finite_stationary_phase_cell hn hk hp hd hT stat _ _ ⟨hp.1,h₁⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h₂ : p ≤ 410/1000
  · exact finite_stationary_phase_cell hn hk hp hd hT stat _ _ ⟨(not_le.mp h₁).le,h₂⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h₃ : p ≤ 430/1000
  · exact finite_stationary_phase_cell hn hk hp hd hT stat _ _ ⟨(not_le.mp h₂).le,h₃⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact finite_stationary_phase_cell hn hk hp hd hT stat _ _ ⟨(not_le.mp h₃).le,hp.2⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Sharp.UniformTail.Stationary

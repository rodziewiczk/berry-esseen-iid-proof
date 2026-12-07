module

public import BerryEsseen.Analysis.StationaryBinomialRemainder
public import BerryEsseen.Analysis.StationaryShortBand
import all BerryEsseen.Analysis.StationaryLogRemainder
import all BerryEsseen.Analysis.StationaryBinomialRemainder
import all BerryEsseen.Analysis.BinomialSecondOrder

/-! # Integrating the stationary remainder from 421 to 2,916

The cutoff (73/8) is exactly 876 panels of width (1/96). Each panel
bounds the error of the same cubic model used at larger sample sizes. The
two seventh-order log coefficients now have separate signed ranges.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BerryEsseen.StationaryPanels

private theorem local_integral_le (price total : ℕ → ℤ)
    (start : total 0 = 0) (next : ∀ i, total (i+1) = total i+price i) {cap : ℕ}
    (cert : 100*total 876 ≤ (cap:ℤ)*96*prawitzGridScale) {f : ℝ → ℝ} (hf : Continuous f)
    (hpanel : ∀ i : ℕ, i < 876 → ∀ u ∈ Icc ((i:ℝ)/96) (((i:ℝ)+1)/96),
      f u ≤ (price i:ℝ)/prawitzGridScale) :
    (∫ u in (0:ℝ)..73/8, f u) ≤ (cap:ℝ)/100 := by
  have step (i : ℕ) (hi : i < 876) :
      (∫ u in (i:ℝ)/96..((i:ℝ)+1)/96, f u) ≤ (price i:ℝ)/(96*prawitzGridScale) := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : (i:ℝ)/96 ≤ ((i:ℝ)+1)/96)
      (hf.intervalIntegrable _ _) (intervalIntegrable_const (c:=(price i:ℝ)/prawitzGridScale))
      (hpanel i hi)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have prefixBound (i : ℕ) (hi : i ≤ 876) :
      (∫ u in (0:ℝ)..(i:ℝ)/96, f u) ≤ (total i:ℝ)/(96*prawitzGridScale) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 ((i:ℝ)/96)) (hf.intervalIntegrable _ _)]
      simpa only [next,Int.cast_add,Nat.cast_one,Nat.cast_succ,add_div] using
        add_le_add (ih (by omega)) (step i (by omega))
  have bound := prefixBound 876 le_rfl
  change (∫ u in (0:ℝ)..(876:ℝ)/96, f u) ≤ _ at bound
  rw [show (876:ℝ)/96=73/8 by norm_num] at bound
  apply bound.trans
  have pos : 0 < (prawitzGridScale:ℝ) := by norm_num [prawitzGridScale]
  have realCert : 100*(total 876:ℝ) ≤ (cap:ℝ)*96*(prawitzGridScale:ℝ) := by exact_mod_cast cert
  apply (div_le_iff₀ (by positivity)).2
  linarith only [realCert]

private theorem core_bound_at_prices (price total : ℕ → ℤ)
    (start : total 0 = 0) (next : ∀ i, total (i+1) = total i+price i) {p : ℝ} {n j cap : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 421 ≤ n) (htop : n ≤ 2916)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    {ratioCap aLo : ℝ} (ratio : (73/8)/Real.sqrt (n:ℝ) ≤ ratioCap)
    (ratioHi : ratioCap ≤ 445/1000)
    (posLog : ∀ x ∈ Icc (0:ℝ) ((602/1000)*(205/100)*ratioCap),
      ∃ a ∈ Icc aLo (1/7:ℝ), Real.log (1+x) = quintic x+(-1/6+a*x)*x^6)
    (panelPrice : let d := (j:ℝ)-(n:ℝ)*p
      let s := 1/Real.sqrt (p*(1-p))
      let t := 1/Real.sqrt (n:ℝ)
      ∀ i u a b, (lowPanel i).mem u → a ∈ Icc aLo (1/7:ℝ) → b ∈ Icc (1/7:ℝ) (5/21) →
        residual (coefficients p d s t (-1/6+a*((1-p)*s*u*t)) (-1/6+b*(-(p*s*u*t))))
          t u (Real.exp (-u^2/2)) (51/50*Real.exp (-(11/25)*u^2)) ≤ (price i:ℝ)/prawitzGridScale)
    (cert : 100*total 876 ≤ (cap:ℤ)*96*prawitzGridScale) :
    binomialCoreAt p n j (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2 := by
  let d := (j:ℝ)-(n:ℝ)*p
  let s := 1/Real.sqrt (p*(1-p))
  let t := 1/Real.sqrt (n:ℝ)
  let F (u : ℝ) := binomialLaplaceIntegrand p n j u - Real.exp (-u^2/2)*binomialModelPoly3 p n d u
  have nn : (0:ℝ)<n := by exact_mod_cast (by omega : 0 < n)
  have np := Real.sqrt_pos.mpr nn
  have pp : 0 < p := by linarith only [hp.1]
  have qp : 0 < 1-p := by linarith only [hp.2]
  have hk : j < n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [hd.2,mul_lt_mul_of_pos_left (show p < 1 by linarith only [hp.2]) nn]
  have s₀ : 0 < s := one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos pp qp))
  have sHi : s ≤ 205/100 := by
    have v : (100/205:ℝ)^2 ≤ p*(1-p) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2),hp.1]
    have h := Real.le_sqrt_of_sq_le v
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos pp qp))).2 (by linarith only [h])
  have dom := (binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_421 (p:=p) (j:=j)
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ hn htop
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩).2.1
  have cont : Continuous F := by dsimp [F,binomialLaplaceIntegrand,binomialModelPoly3]; fun_prop
  have h := local_integral_le price total start next cert (f:=fun u => (n:ℝ)^2*F u) (continuous_const.mul cont) (by
    intro i hi u hu
    have u₀ : 0 ≤ u := (by positivity : (0:ℝ) ≤ (i:ℝ)/96).trans hu.1
    have uHi : u ≤ 73/8 := by
      have ir : (i:ℝ)+1 ≤ 876 := by exact_mod_cast (by omega : i+1 ≤ 876)
      linarith only [hu.2,ir]
    have ut : 0 ≤ u*t ∧ u*t ≤ ratioCap := by
      rw [show u*t = u/Real.sqrt (n:ℝ) by dsimp [t];ring]
      exact ⟨div_nonneg u₀ np.le,(div_le_div_of_nonneg_right uHi np.le).trans ratio⟩
    have side (a : ℝ) (ha : a ∈ Icc 0 (602/1000:ℝ)) : a*s*u*t ∈ Icc 0 ((602/1000)*(205/100)*ratioCap:ℝ) := by
      rw [mul_assoc (a*s)]
      exact ⟨mul_nonneg (mul_nonneg ha.1 s₀.le) ut.1,
        (mul_le_mul (mul_le_mul ha.2 sHi s₀.le (by norm_num)) ut.2 ut.1 (by norm_num))⟩
    have hx := side (1-p) ⟨qp.le,by linarith only [hp.1]⟩
    have hw : p*s*u*t ∈ Icc (0:ℝ) (2/5) := by
      rw [mul_assoc (p*s)]
      exact ⟨mul_nonneg (mul_nonneg pp.le s₀.le) ut.1,
        (mul_le_mul (mul_le_mul hp.2 sHi s₀.le (by norm_num)) (ut.2.trans ratioHi) ut.1 (by norm_num)).trans (by norm_num)⟩
    have hz : -(p*s*u*t) ∈ Icc (-2/5:ℝ) 0 := ⟨by linarith only [hw.2],by linarith only [hw.1]⟩
    obtain ⟨a,ha,l₁⟩ := posLog _ hx
    obtain ⟨b,hb,l₂⟩ := log_one_add_seventh_neg hz
    apply scaled_error_le_price pp qp np hk (dom u ⟨u₀,uHi⟩) _ _
      (by linarith only [hx.1]) (by linarith only [hz.1]) l₁ l₂
    apply panelPrice i u a b _ ha hb
    apply band_mem (by decide)
    push_cast
    exact hu)
  rw [intervalIntegral.integral_const_mul] at h
  exact (le_div_iff₀ (sq_pos_of_pos nn)).mpr (by change (∫ u in 0..73/8, F u)*(n:ℝ)^2 ≤ _; rwa [mul_comm])

/-- The integer price of one probability and phase box controls the
signed beta integral uniformly on that box. -/
theorem core_bound_low (B : LowBox) {p : ℝ} {n j cap : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 700 ≤ n) (htop : n ≤ 2916)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (pr : B.prob.mem p) (phase : B.phase.mem ((j:ℝ)-(n:ℝ)*p))
    (sigma : B.sigma.mem (1/Real.sqrt (p*(1-p))))
    (cert : 100*lowTotal B 876 ≤ (cap:ℤ)*96*prawitzGridScale) :
    binomialCoreAt p n j (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2 := by
  let t := 1/Real.sqrt (n:ℝ)
  have np : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  obtain ⟨root,ratio,_,_⟩ := stationary_scale_fixed_from_700 hn htop
  have nsq : Real.sqrt (n:ℝ) ≤ 54 := (Real.sqrt_le_left (by norm_num)).mpr (by exact_mod_cast htop)
  have time : lowTime.mem t := by
    apply band_mem (by decide)
    change (529:ℝ)/28566 ≤ 1/Real.sqrt (n:ℝ) ∧ 1/Real.sqrt (n:ℝ) ≤ 1080/28566
    rw [show (529:ℝ)/28566=1/54 by norm_num,show (1080:ℝ)/28566=20/529 by norm_num]
    exact ⟨one_div_le_one_div_of_le np nsq,(show 1/Real.sqrt (n:ℝ) ≤ 20/529 by rw [div_le_div_iff₀ np (by norm_num)]; linarith only [root])⟩
  apply core_bound_at_prices (lowPrice B) (lowTotal B) rfl (fun _ => rfl)
    hp (by omega) htop hd ratio (by norm_num) (aLo:=1/10) _ _ cert
  · intro x hx
    exact log_one_add_seventh_pos_three_sevenths ⟨hx.1,by linarith only [hx.2]⟩
  · dsimp only
    intro i u a b hu ha hb
    exact lowPrice_sound B i pr phase sigma time ha hb hu

/-- Either short time band bounds the integral on its full sample-size interval. -/
theorem core_bound_short (w : ShortBand) (B : LowBox) {p : ℝ} {n j cap : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hb : n ∈ w.samples)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (pr : B.prob.mem p) (phase : B.phase.mem ((j:ℝ)-(n:ℝ)*p))
    (sigma : B.sigma.mem (1/Real.sqrt (p*(1-p))))
    (cert : 100*shortTotal w B 876 ≤ (cap:ℤ)*96*prawitzGridScale) :
    binomialCoreAt p n j (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2 := by
  have bounds := w.sample_bounds hb
  have low : (421:ℝ) ≤ n := by exact_mod_cast bounds.1
  have root : 2051/100 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [low])
  have ratio : (73/8)/Real.sqrt (n:ℝ) ≤ 445/1000 :=
    (div_le_iff₀ (by linarith only [root])).2 (by linarith only [root])
  apply core_bound_at_prices (shortPrice w B) (shortTotal w B) rfl (fun _ => rfl)
    hp bounds.1 (by omega) hd ratio le_rfl (aLo:=2/25) _ _ cert
  · intro x hx
    have h : x ∈ Icc (0:ℝ) (3/4) := ⟨hx.1,by linarith only [hx.2]⟩
    obtain ⟨a,ha,eq⟩ := log_one_add_seventh_band (by norm_num) (by norm_num) (by norm_num) h
    exact ⟨a,⟨by linarith only [ha.1],by linarith only [ha.2]⟩,eq⟩
  · dsimp only
    intro i u a b hu ha hb'
    exact shortPrice_sound w B i pr phase sigma (w.time_mem hb) ha ⟨hb'.1,by linarith only [hb'.2]⟩ hu

/-- The same integral argument with the narrower time band for 625–700. -/
theorem core_bound_625 (B : LowBox) {p : ℝ} {n j cap : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 625 ≤ n) (htop : n ≤ 700)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (pr : B.prob.mem p) (phase : B.phase.mem ((j:ℝ)-(n:ℝ)*p))
    (sigma : B.sigma.mem (1/Real.sqrt (p*(1-p))))
    (cert : 100*midTotal B 876 ≤ (cap:ℤ)*96*prawitzGridScale) :
    binomialCoreAt p n j (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2 :=
  core_bound_short .upper B hp ⟨by omega,htop⟩ hd pr phase sigma cert

end BerryEsseen.StationaryPanels

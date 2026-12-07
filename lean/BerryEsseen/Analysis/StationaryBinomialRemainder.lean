module

public import BerryEsseen.Analysis.StationaryPanelIntegration
public import BerryEsseen.Analysis.StationaryLogRemainder
public import BerryEsseen.Certificates.StationaryBinomialSmallPanels
public import BerryEsseen.Analysis.BinomialSecondOrder
import all BerryEsseen.Analysis.BinomialSecondOrder

/-! # The signed Laplace error on the stationary Bernoulli band

Write t = 1/√n. The logarithm has the form −u²/2 + t a + t² b +
t³ c + t⁴ r. Both sixth logarithm remainders in r have a known negative
coefficient. After removal of the cubic exponential model, the remaining
expression can be priced directly on Gaussian integration panels.
-/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen.StationaryPanels

private def quintic (x : ℝ) := x-x^2/2+x^3/3-x^4/4+x^5/5

/-- The integral of the logarithm's sixth-order remainder has a strictly
negative coefficient even for positive arguments. At zero any such
coefficient represents the same value. -/
private theorem log_coefficient {x : ℝ} (hx : x ∈ Icc (-1/5:ℝ) (1/5)) :
    ∃ e ∈ Icc (-1/4:ℝ) (-5/36), Real.log (1+x) = quintic x+e*x^6 := by
  let g (v : ℝ) := Real.log (1+v)-quintic v+(5/36)*v^6
  have deriv : ∀ v ∈ Icc (-1/5:ℝ) (1/5),
      HasDerivAt g (v^5*(5*v-1)/(6*(1+v))) v := by
    intro v hv
    have h : 1+v ≠ 0 := by linarith only [hv.1]
    have dlog := ((hasDerivAt_id v).const_add 1).log h
    have dpoly := (((((hasDerivAt_id v).sub ((hasDerivAt_pow 2 v).div_const 2)).add
      ((hasDerivAt_pow 3 v).div_const 3)).sub ((hasDerivAt_pow 4 v).div_const 4)).add
      ((hasDerivAt_pow 5 v).div_const 5))
    apply ((dlog.sub dpoly).add ((hasDerivAt_pow 6 v).const_mul (5/36))).congr_deriv
    simp only [id_eq]; field_simp [h]; ring
  have hzero : g 0 = 0 := by simp [g,quintic]
  have upper : g x ≤ 0 := by
    rcases le_total x 0 with h|h
    · have mono : MonotoneOn g (Icc (-1/5:ℝ) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact continuousOn_of_forall_continuousAt fun v hv => (deriv v ⟨hv.1,by linarith only [hv.2]⟩).continuousAt
        · intro v hv; rw [interior_Icc] at hv
          exact (deriv v ⟨hv.1.le,by linarith only [hv.2]⟩).differentiableAt.differentiableWithinAt
        · intro v hv; rw [interior_Icc] at hv
          rw [(deriv v ⟨hv.1.le,by linarith only [hv.2]⟩).deriv]
          exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
            ((show Odd 5 by decide).pow_nonpos hv.2.le) (by linarith only [hv.2]))
            (by linarith only [hv.1])
      simpa only [hzero] using mono ⟨hx.1,h⟩ ⟨by norm_num,le_rfl⟩ h
    · have anti : AntitoneOn g (Icc (0:ℝ) (1/5)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact continuousOn_of_forall_continuousAt fun v hv => (deriv v ⟨by linarith only [hv.1],hv.2⟩).continuousAt
        · intro v hv; rw [interior_Icc] at hv
          exact (deriv v ⟨by linarith only [hv.1],hv.2.le⟩).differentiableAt.differentiableWithinAt
        · intro v hv; rw [interior_Icc] at hv
          rw [(deriv v ⟨by linarith only [hv.1],hv.2.le⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (pow_nonneg hv.1.le 5) (by linarith only [hv.2])) (by linarith only [hv.1])
      simpa only [hzero] using anti ⟨le_rfl,by norm_num⟩ ⟨h,hx.2⟩ h
  by_cases z : x = 0
  · subst x; exact ⟨-1/4,⟨le_rfl,by norm_num⟩,by simp [quintic]⟩
  have pos : 0 < x^6 := by positivity
  refine ⟨(Real.log (1+x)-quintic x)/x^6,⟨(le_div_iff₀ pos).2 ?_,(div_le_iff₀ pos).2 ?_⟩,?_⟩
  · simpa only [quintic,neg_div] using (log_one_add_quintic_bounds hx).1
  · dsimp [g] at upper; linarith only [upper]
  · rw [div_mul_cancel₀ _ pos.ne']; ring

/-- Exact weighted logarithmic expansion in Gaussian coordinates. -/
private theorem weighted_log {p d s t u e₁ e₂ J K : ℝ}
    (hs : s^2*(p*(1-p))=1) (hj : J*t^2=p+t^2*d) (hk : K*t^2=1-p-t^2*(1+d))
    (ht : t ≠ 0)
    (l₁ : Real.log (1+(1-p)*s*u*t) = quintic ((1-p)*s*u*t)+e₁*((1-p)*s*u*t)^6)
    (l₂ : Real.log (1+ -(p*s*u*t)) = quintic (-(p*s*u*t))+e₂*(-(p*s*u*t))^6) :
    let c := coefficients p d s t e₁ e₂
    J*Real.log (1+(1-p)*s*u*t)+K*Real.log (1+ -(p*s*u*t)) =
      -u^2/2+t*aTerm c u+t^2*bTerm c u+t^3*cTerm c u+t^4*rTerm c t u := by
  dsimp only
  rw [l₁,l₂]
  apply (mul_right_cancel₀ (pow_ne_zero 2 ht))
  rw [show (J*(quintic ((1-p)*s*u*t)+e₁*((1-p)*s*u*t)^6)+
      K*(quintic (-(p*s*u*t))+e₂*(-(p*s*u*t))^6))*t^2 =
    (J*t^2)*(quintic ((1-p)*s*u*t)+e₁*((1-p)*s*u*t)^6)+
    (K*t^2)*(quintic (-(p*s*u*t))+e₂*(-(p*s*u*t))^6) by ring, hj,hk]
  dsimp [quintic,coefficients,aTerm,bTerm,cTerm,rTerm,NatDivide.divNat,realNatDivide]
  linear_combination (-u^2*t^2/2 + (1-2*p)*s*u^3*t^3/3 -
    (p^3+(1-p)^3)*s^2*u^4*t^4/4 + (1-2*p)*(p^2+(1-p)^2)*s^3*u^5*t^5/5)*hs

private theorem exp_model_error (a b c r t u : ℝ)
    (G : ℝ) (g : G = Real.exp (-u^2/2))
    (H : ℝ) (h : G*max 1 (Real.exp (t*a+t^2*b+t^3*c+t^4*r)) ≤ H) :
    G*Real.exp (t*a+t^2*b+t^3*c+t^4*r) -
      G*(1+t*a+(t^2*b+(t*a)^2/2)+(t^3*c+t*a*(t^2*b)+(t*a)^3/6)) ≤
    t^4*(G*(r+a*(c+t*r)+(b+t*c+t^2*r)^2/2+a^2*(b+t*c+t^2*r)/2+
      t*a*(b+t*c+t^2*r)^2/2+t^2*(b+t*c+t^2*r)^3/6)+
      H*(a+t*(b+t*c+t^2*r))^4/24) := by
  let y := t*a+t^2*b+t^3*c+t^4*r
  have gp : 0 ≤ G := by rw [g]; exact (Real.exp_pos _).le
  have q := mul_le_mul_of_nonneg_left (exp_sub_cubic_bounds y).2 gp
  have pay := mul_le_mul_of_nonneg_right h (show 0 ≤ y^4/24 by positivity)
  change G*max 1 (Real.exp y)*(y^4/24) ≤ _ at pay
  let D := t^4*G*(r+a*(c+t*r)+(b+t*c+t^2*r)^2/2+a^2*(b+t*c+t^2*r)/2+
          t*a*(b+t*c+t^2*r)^2/2+t^2*(b+t*c+t^2*r)^3/6)
  calc
    _ = G*(Real.exp y-(1+y+y^2/2+y^3/6))+D := by dsimp [y,D]; ring
    _ ≤ (G*max 1 (Real.exp y))*(y^4/24)+D :=
      add_le_add (q.trans_eq (by ring)) le_rfl
    _ ≤ H*(y^4/24)+D := add_le_add pay le_rfl
    _ = _ := by dsimp [y,D]; ring


private theorem inv_sigma_band {p : ℝ} (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) :
    1/Real.sqrt (p*(1-p)) ∈ Icc (2018/1000:ℝ) (2036/1000) := by
  have v₀ : 241536/1000000 ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-408/1000-p by linarith only [hp.2])]
  have v₁ : p*(1-p) ≤ 2451/10000 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1-430/1000-p by linarith only [hp.2])]
  have pos := Real.sqrt_pos.mpr (by linarith only [v₀] : 0 < p*(1-p))
  constructor
  · apply (le_div_iff₀ pos).mpr
    have := (Real.sqrt_le_left (by norm_num : 0 ≤ (1000/2018:ℝ))).mpr
      (by linarith only [v₁] : p*(1-p) ≤ (1000/2018:ℝ)^2)
    linarith only [this]
  · apply (div_le_iff₀ pos).mpr
    have := Real.le_sqrt_of_sq_le (by linarith only [v₀] : (1000/2036:ℝ)^2 ≤ p*(1-p))
    linarith only [this]

/-- The allowed logarithm arguments and the time ratio are linked to the
enclosure used by the finite certificate. -/
private def ratioCap (B : ParameterBox) : ℝ := if B.refinedLog then 19/100 else 1/7
private def logRadius (B : ParameterBox) : ℝ := if B.refinedLog then 1/4 else 1/5

private theorem log_pair (B : ParameterBox) (i : ℕ) {p s t u : ℝ}
    (hp : B.prob.mem p) (hs : sBox.mem s) (ht : B.invRoot.mem t) (hu : (panel i).mem u)
    (hX : (1-p)*s*u*t ∈ Icc 0 (logRadius B)) (hZ : p*s*u*t ∈ Icc 0 (logRadius B)) :
    ∃ e₁ e₂ : ℝ, (logRanges B (panel i)).1.mem e₁ ∧ (logRanges B (panel i)).2.mem e₂ ∧
      Real.log (1+(1-p)*s*u*t) = quintic ((1-p)*s*u*t)+e₁*((1-p)*s*u*t)^6 ∧
      Real.log (1+ -(p*s*u*t)) = quintic (-(p*s*u*t))+e₂*(-(p*s*u*t))^6 := by
  cases mode : B.refinedLog with
  | false =>
    have rad : logRadius B = 1/5 := by simp [logRadius,mode]
    rw [rad] at hX hZ
    obtain ⟨a,ha,A⟩ := log_coefficient (x:=(1-p)*s*u*t) ⟨by linarith only [hX.1],hX.2⟩
    obtain ⟨b,hb,Z⟩ := log_coefficient (x:= -(p*s*u*t)) ⟨by linarith only [hZ.2],by linarith only [hZ.1]⟩
    exact ⟨a,b,by simpa [logRanges,mode] using logBox_mem ha,
      by simpa [logRanges,mode] using logBox_mem hb,A,Z⟩
  | true =>
    have rad : logRadius B = 1/4 := by simp [logRadius,mode]
    rw [rad] at hX hZ
    obtain ⟨a,ha,A⟩ := log_one_add_seventh_coefficient (z:=(1-p)*s*u*t)
      ⟨by linarith only [hX.1],hX.2⟩
    obtain ⟨b,hb,Z⟩ := log_one_add_seventh_coefficient (z:= -(p*s*u*t))
      ⟨by linarith only [hZ.2],by linarith only [hZ.1]⟩
    have boxes := refined_log_mem mode hp hs hu ht ha hb
    exact ⟨_,_,boxes.1,boxes.2,A,Z⟩

-- Once the two logarithm coefficients are known, the error algebra
-- is independent of the subdivision and how its price was produced.
set_option maxHeartbeats 700000 in
private theorem scaled_error_le_price {p u price : ℝ} {n j : ℕ} (pp : 0 < p)
    (qp : 0 < 1-p) (np : 0 < Real.sqrt (n:ℝ)) (hk : j < n)
    (hupper : binomialLaplaceIntegrand p n j u ≤ 51/50*Real.exp (-(11/25:ℝ)*u^2)) :
    let d := (j:ℝ)-(n:ℝ)*p
    let s := 1/Real.sqrt (p*(1-p))
    let t := 1/Real.sqrt (n:ℝ)
    let x := (1-p)*s*u*t
    let z := -(p*s*u*t)
    ∀ e₁ e₂ : ℝ, 0 < 1+x → 0 < 1+z →
      Real.log (1+x) = quintic x+e₁*x^6 → Real.log (1+z) = quintic z+e₂*z^6 →
      residual (coefficients p d s t e₁ e₂) t u (Real.exp (-u^2/2))
        (51/50*Real.exp (-(11/25:ℝ)*u^2)) ≤ price →
      (n:ℝ)^2*(binomialLaplaceIntegrand p n j u-
        Real.exp (-u^2/2)*binomialModelPoly3 p n d u) ≤ price := by
  dsimp only
  intro e₁ e₂ hx hz l₁ l₂ charge
  let d := (j:ℝ)-(n:ℝ)*p
  let σ := Real.sqrt (p*(1-p))
  let s := 1/σ
  let t := 1/Real.sqrt (n:ℝ)
  let m := n-1-j
  have npos := Real.sqrt_pos.mp np
  have sp : 0 < σ := Real.sqrt_pos.mpr (mul_pos pp qp)
  have hσ : σ^2=p*(1-p) := Real.sq_sqrt (mul_nonneg pp.le qp.le)
  have hsn : Real.sqrt (n:ℝ)^2=(n:ℝ) := Real.sq_sqrt npos.le
  have st : t^2*(n:ℝ)=1 := by dsimp [t]; rw [div_pow,hsn]; field_simp
  have sv : s^2*(p*(1-p))=1 := by dsimp [s]; rw [div_pow,← hσ]; field_simp
  have tpos : 0 < t := one_div_pos.mpr np
  have hm : (m:ℝ) = (n:ℝ)-1-(j:ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  let C := coefficients p d s t e₁ e₂
  let a := aTerm C u
  let b := bTerm C u
  let c := cTerm C u
  let r := rTerm C t u
  let y := t*a+t^2*b+t^3*c+t^4*r
  have jeq : (j:ℝ)*t^2 = p+t^2*d := by dsimp [d]; linear_combination p*st
  have meq : (m:ℝ)*t^2 = 1-p-t^2*(1+d) := by rw [hm]; dsimp [d]; linear_combination (1-p)*st
  have hlog := weighted_log sv jeq meq tpos.ne' l₁ l₂
  change (j:ℝ)*_+(m:ℝ)*_ = -u^2/2+t*a+t^2*b+t^3*c+t^4*r at hlog
  have conv₁ : σ*u/(p*Real.sqrt (n:ℝ))=(1-p)*s*u*t := by
    dsimp [s,t]; field_simp [sp.ne',np.ne',pp.ne']; linear_combination u*hσ
  have conv₂ : σ*u/((1-p)*Real.sqrt (n:ℝ))=p*s*u*t := by
    dsimp [s,t]; field_simp [sp.ne',np.ne',qp.ne']; linear_combination u*hσ
  have integrand : binomialLaplaceIntegrand p n j u = Real.exp (-u^2/2)*Real.exp y := by
    change (1+σ*u/(p*Real.sqrt (n:ℝ)))^j*(1-σ*u/((1-p)*Real.sqrt (n:ℝ)))^m=_
    rw [conv₁,conv₂, sub_eq_add_neg 1 (p*s*u*t),← Real.exp_add]
    have eq : -u^2/2+y = (j:ℝ)*Real.log (1+(1-p)*s*u*t)+(m:ℝ)*Real.log (1+ -(p*s*u*t)) := by
      dsimp [y]; linarith only [hlog]
    rw [eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hx, Real.exp_log hz]
  have s2 : 1/(p*(1-p))=s^2 := by dsimp [s]; rw [div_pow,hσ,one_pow]
  have split : binomialModelPoly3 p n d u =
      1+t*a+(t^2*b+(t*a)^2/2)+(t^3*c+t*a*(t^2*b)+(t*a)^3/6) := by
    have eqn : 1/(n:ℝ) = t^2 := by dsimp [t]; rw [div_pow,hsn,one_pow]
    have A : ((p+d)*u+(1-2*p)/3*u^3)/(σ*Real.sqrt (n:ℝ))=t*a := by
      dsimp [C,a,coefficients,aTerm,s,t,NatDivide.divNat,realNatDivide]; ring
    have B : ((p^2+d*(2*p-1))/2*u^2-(p^3+(1-p)^3)/4*u^4)/((n:ℝ)*p*(1-p))=t^2*b := by
      dsimp [b,C,bTerm,coefficients,NatDivide.divNat,realNatDivide]; rw [← s2,← eqn]; field_simp [pp.ne',qp.ne',npos.ne']; ring
    have T : ((d*(1-p)^3+(1+d)*p^3)/3*u^3+((1-p)^4-p^4)/5*u^5)/
        ((n:ℝ)*Real.sqrt (n:ℝ)*σ*p*(1-p))=t^3*c := by
      dsimp [c,C,cTerm,coefficients,NatDivide.divNat,realNatDivide]
      rw [show t^3=t^2*t by ring,show s^3=s^2*s by ring,← eqn,← s2]
      dsimp [t,s]; field_simp [pp.ne',qp.ne',npos.ne',np.ne',sp.ne']; ring
    dsimp only [binomialModelPoly3]
    rw [A,B,T]
  have hmajor : Real.exp (-u^2/2)*max 1 (Real.exp y) ≤ 51/50*Real.exp (-(11/25:ℝ)*u^2) := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le,mul_one,← integrand]
    apply max_le _ hupper
    exact (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg u])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have upper := exp_model_error a b c r t u _ rfl _ hmajor
  have priced : Real.exp (-u^2/2)*Real.exp y -
      Real.exp (-u^2/2)*(1+t*a+(t^2*b+(t*a)^2/2)+(t^3*c+t*a*(t^2*b)+(t*a)^3/6)) ≤
      t^4*residual C t u (Real.exp (-u^2/2)) (51/50*Real.exp (-(11/25:ℝ)*u^2)) := by
    apply upper.trans_eq
    dsimp only [residual,NatDivide.divNat,realNatDivide]
    change _ = t^4*(_*(r+a*(c+t*r)+(b+t*c+t^2*r)^2/2+
      a^2*((b+t*c+t^2*r)/2)+t*a*((b+t*c+t^2*r)^2/2)+t^2*((b+t*c+t^2*r)^3/6))+
      _*((a+t*(b+t*c+t^2*r))^4/24))
    ring
  rw [integrand,show (j:ℝ)-(n:ℝ)*p=d from rfl,split]
  have unit : (n:ℝ)^2*t^4=1 := by linear_combination ((n:ℝ)*t^2+1)*st
  exact (mul_le_mul_of_nonneg_left priced (sq_nonneg (n:ℝ))).trans
    (by rw [← mul_assoc,unit,one_mul]; exact charge)

set_option maxHeartbeats 700000 in
private theorem scaled_error_le_panel (B : ParameterBox) (i : ℕ) {p u : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hbox : B.prob.mem p)
    (np : 0 < Real.sqrt (n:ℝ)) (hT : B.invRoot.mem (1/Real.sqrt (n:ℝ)))
    (phase : B.phase.mem ((j:ℝ)-(n:ℝ)*p)) (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (hu : 0 ≤ u) (hur : u/Real.sqrt (n:ℝ) ≤ ratioCap B) (hpanel : (panel i).mem u)
    (hupper : binomialLaplaceIntegrand p n j u ≤ 51/50*Real.exp (-(11/25:ℝ)*u^2)) :
    (n:ℝ)^2*(binomialLaplaceIntegrand p n j u-
      Real.exp (-u^2/2)*binomialModelPoly3 p n ((j:ℝ)-(n:ℝ)*p) u) ≤
        (panelPrice B i:ℝ)/prawitzGridScale := by
  let d := (j:ℝ)-(n:ℝ)*p
  let σ := Real.sqrt (p*(1-p))
  let s := 1/σ
  let t := 1/Real.sqrt (n:ℝ)
  have npos := Real.sqrt_pos.mp np
  have pp : 0 < p := by linarith only [hp.1]
  have qp : 0 < 1-p := by linarith only [hp.2]
  have si : s ∈ Icc (2018/1000:ℝ) (2036/1000) := inv_sigma_band hp
  have tpos : 0 < t := one_div_pos.mpr np
  have R : 0 ≤ u*t ∧ u*t ≤ ratioCap B := ⟨mul_nonneg hu tpos.le, by simpa [t,div_eq_mul_inv] using hur⟩
  have side (a : ℝ) (ha : a ∈ Icc (0:ℝ) (3/5)) : a*s*u*t ∈ Icc (0:ℝ) (logRadius B) := by
    rw [mul_assoc (a*s)]
    refine ⟨mul_nonneg (mul_nonneg ha.1 (by linarith only [si.1])) R.1,?_⟩
    exact (mul_le_mul (mul_le_mul ha.2 si.2 (by linarith only [si.1]) (by norm_num))
      R.2 R.1 (by norm_num)).trans (by cases mode : B.refinedLog <;> norm_num [ratioCap,logRadius,mode])
  have hX := side (1-p) ⟨qp.le,by linarith only [hp.1]⟩
  have hZ := side p ⟨pp.le,by linarith only [hp.2]⟩
  have radSmall : logRadius B ≤ 1/4 := by cases mode : B.refinedLog <;> norm_num [logRadius,mode]
  obtain ⟨e₁,e₂,he₁,he₂,l₁,l₂⟩ := log_pair B i hbox (band_mem (by decide) si) hT hpanel hX hZ
  have hk : j < n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [hd.2, mul_lt_mul_of_pos_left (show p<1 by linarith only [hp.2]) npos]
  apply scaled_error_le_price pp qp np hk hupper e₁ e₂
    (by linarith only [hX.1]) (by linarith only [hZ.2,radSmall]) l₁ l₂
  exact panelPrice_sound B i hbox phase (band_mem (by decide) si) hT he₁ he₂ hpanel

private theorem core_of_panels (B : ParameterBox) (m cap : ℕ) {p M : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 0 < n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (pr : B.prob.mem p) (phase : B.phase.mem ((j:ℝ)-(n:ℝ)*p))
    (time : B.invRoot.mem (1/Real.sqrt (n:ℝ))) (limits : M ∈ Icc 0 ((m:ℝ)/32))
    (ratio : M/Real.sqrt (n:ℝ) ≤ ratioCap B)
    (dom : ∀ u ∈ Icc 0 M, binomialLaplaceIntegrand p n j u ≤ 51/50*Real.exp (-(11/25:ℝ)*u^2))
    (cert : 10*panelTotal B m ≤ cap*32*prawitzGridScale) :
    binomialCoreAt p n j M ≤ ((cap:ℝ)/10)/(n:ℝ)^2 := by
  let F (u : ℝ) := binomialLaplaceIntegrand p n j u -
    Real.exp (-u^2/2)*binomialModelPoly3 p n ((j:ℝ)-(n:ℝ)*p) u
  have N : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have cont : Continuous F := by
    dsimp [F,binomialLaplaceIntegrand,binomialModelPoly3]; fun_prop
  have scaled := integral_le_of_certified_panels B m cap cert limits
    (f:=fun u => (n:ℝ)^2*F u) ((continuous_const.mul cont).continuousOn) (by
      intro i _ u hu panelMem
      apply scaled_error_le_panel B i hp pr (Real.sqrt_pos.mpr N) time phase hd hu.1
        ((div_le_div_of_nonneg_right hu.2 (Real.sqrt_nonneg _)).trans ratio) _ (dom u hu)
      apply band_mem (by decide)
      push_cast
      exact panelMem)
  rw [intervalIntegral.integral_const_mul] at scaled
  apply (le_div_iff₀ (sq_pos_of_pos N)).mpr
  change (∫ u in 0..M, F u)*(n:ℝ)^2 ≤ _
  rwa [mul_comm]

/-- Signed error in the Laplace integral, uniform on the stationary band.
On the three middle probability rows the tighter panel sum applies. -/
theorem core_bound (inner : Bool) {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000))
    (hband : inner = true → p ∈ Icc (416/1000:ℝ) (422/1000))
    (hn : 10000 ≤ n) (htop : n ≤ 100000)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binomialCoreAt p n j (3*fourthSqrt n^2) ≤ (if inner then 54/10 else 8)/(n:ℝ)^2 := by
  let M := 3*fourthSqrt n^2
  obtain ⟨root,_,_,_,ratio,_,_⟩ := scale_bounds_from_10000 hn
  have limits : M ∈ Icc 0 15 := by
    have cap : fourthSqrt n^2 ≤ 5 := by
      by_contra! bad
      have h := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ) ≤ 5) (by decide : 8 ≠ 0)
      rw [← pow_mul,show 2*8=16 by decide,fourthSqrt_pow_sixteen] at h
      have nr : (n:ℝ) ≤ 100000 := by exact_mod_cast htop
      linarith only [h,nr]
    exact ⟨by dsimp [M]; positivity,by dsimp [M]; linarith only [cap]⟩
  have box : (pBox inner).mem p := by
    cases inner with
    | false => exact band_mem (by decide) hp
    | true => exact band_mem (by decide) (hband rfl)
  have time : tBox.mem (1/Real.sqrt (n:ℝ)) := by
    apply band_mem (by decide)
    constructor
    · norm_num only [Nat.cast_zero, zero_div]
      exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using
        one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) root
  have h := core_of_panels (coarseBox inner) 480 (if inner then 54 else 80) hp (by omega)
    hd box (dBox_mem hd) time (by simpa only [Nat.cast_ofNat, show (480:ℝ)/32=15 by norm_num] using limits) (ratio.trans (by change (1/10:ℝ) ≤ 1/7; norm_num))
    (binomialLaplaceIntegrand_stationary_core_and_tail_upper hp hn hd).2.1 (total_le inner)
  cases inner <;> norm_num at h ⊢ <;> exact h

/-- At the lower sample size the middle three probability rows are split
into eight parameter boxes. Each integral ends before Gaussian coordinate 11. -/
theorem core_bound_from_4900 (inner : Bool) {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000))
    (hband : inner = true → p ∈ Icc (416/1000:ℝ) (422/1000))
    (hn : 4900 ≤ n) (htop : n ≤ 10000)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binomialCoreAt p n j ((10/3)*fourthSqrt n^2) ≤ (if inner then 36/10 else 8)/(n:ℝ)^2 := by
  let M := (10/3:ℝ)*fourthSqrt n^2
  obtain ⟨root,_,_,_,ratio,_,_⟩ := scale_bounds_from_4900 hn
  have limits : M ∈ Icc 0 ((352:ℝ)/32) := by
    have cap : fourthSqrt n^2 ≤ 33/10 := by
      by_contra! bad
      have h := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ) ≤ 33/10) (by decide : 8 ≠ 0)
      rw [← pow_mul,show 2*8=16 by decide,fourthSqrt_pow_sixteen] at h
      have nr : (n:ℝ) ≤ 10000 := by exact_mod_cast htop
      linarith only [h,nr]
    exact ⟨by dsimp [M]; positivity,by dsimp [M]; linarith only [cap]⟩
  have time : (band 0 1 70).mem (1/Real.sqrt (n:ℝ)) := by
    apply band_mem (by decide)
    constructor
    · norm_num only [Nat.cast_zero, zero_div]
      exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using
        one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 70) root
  have dom := (binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_4900 hp hn hd).2.1
  cases inner with
  | false =>
    have h := core_of_panels wideBox 352 80 hp (by omega) hd (band_mem (by decide) hp)
      (dBox_mem hd) time limits ratio dom wide_total_le
    norm_num at h ⊢; exact h
  | true =>
    obtain ⟨a,b,pr,phase⟩ := narrowBox_cover (hband rfl) hd
    exact core_of_panels (narrowBox a b) 352 36 hp (by omega) hd pr phase time limits ratio dom
      (narrow_total_le a b)

/-- A fixed Gaussian cutoff suffices on this finite interval. Each outer
probability band is priced separately. -/
theorem core_bound_from_2500 {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 2500 ≤ n) (htop : n ≤ 4900)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binomialCoreAt p n j (19/2) ≤
      (if p ∈ Icc (416/1000:ℝ) (422/1000) then 28/10 else 59/10)/(n:ℝ)^2 := by
  have limits : (19/2:ℝ) ∈ Icc 0 ((304:ℝ)/32) := ⟨by norm_num,by norm_num⟩
  have root : 50 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have ratio : (19/2:ℝ)/Real.sqrt (n:ℝ) ≤ 19/100 := by
    apply (div_le_iff₀ (by linarith only [root])).2
    linarith only [root]
  have dom := (binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_2500 hp hn htop hd).2.1
  by_cases mid : p ∈ Icc (416/1000:ℝ) (422/1000)
  · rw [ite_eq_left mid]
    obtain ⟨j₀,k,pr,phase⟩ := narrowBox_cover mid hd
    exact core_of_panels (smallInner j₀ k) 304 28 hp (by omega) hd pr phase
      (smallTime_mem hn htop) limits ratio dom (smallInner_total_le j₀ k)
  · rw [ite_eq_right mid]
    have off : p ≤ 416/1000 ∨ 422/1000 ≤ p := by
      by_contra! within
      exact mid ⟨within.1.le,within.2.le⟩
    obtain ⟨right,pr⟩ := smallOuter_cover hp off
    exact core_of_panels (smallOuter right) 304 59 hp (by omega) hd pr (dBox_mem hd)
      (smallTime_mem hn htop) limits ratio dom (smallOuter_total_le right)

end BerryEsseen.StationaryPanels

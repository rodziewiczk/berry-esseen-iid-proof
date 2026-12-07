module

public import BerryEsseen.Analysis.BinomialCentralAsymptotics

/-! # A Gaussian envelope for the stationary beta density

Let `d = j - np`, `σ² = p(1-p)`, and `t = u/√n`. In Gaussian coordinates the
log density has derivative
`((p+d)/(σ√n) - (1-1/n)u) / (1 + ((1-2p)/σ)t - t²)`.
On the central probability strip its denominator lies between 3/4 and
`1/(4σ²)` for `0 ≤ t ≤ 1/2`. Integrating the derivative yields the Gaussian
majorant used to price the exponential remainder. An atom-score estimate
at the smaller indices also needs the beta prefactor, the integrated Taylor
error, and the tail beyond the truncation point. -/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen

/-- Integrate a linear upper bound on the logarithmic derivative of the
two binomial factors. The quadratic exponent absorbs the linear term. -/
private theorem gaussian_of_log_slope {a b u : ℝ} {j m : ℕ} (hu : 0 ≤ u)
    (slope : ∀ z ∈ Icc 0 u, 0 < 1+a*z ∧ 0 < 1-b*z ∧
      (j:ℝ)*a/(1+a*z)-(m:ℝ)*b/(1-b*z) ≤ 3/100-(19/20)*z) :
    (1+a*u)^j*(1-b*u)^m ≤ (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) := by
  let F (z : ℝ) := (j:ℝ)*Real.log (1+a*z)+(m:ℝ)*Real.log (1-b*z)-
    (3/100*z-(19/40)*z^2)
  have der (z : ℝ) (hz : z ∈ Icc 0 u) :
      ∃ y ≤ 0, HasDerivAt F y z := by
    obtain ⟨za,zb,hi⟩ := slope z hz
    let y := (j:ℝ)*a/(1+a*z)-(m:ℝ)*b/(1-b*z)
    refine ⟨y-(3/100-(19/20)*z),by linarith only [hi],?_⟩
    have A := (((hasDerivAt_id z).const_mul a).const_add 1).log za.ne'
    have B := (((hasDerivAt_id z).const_mul b).const_sub 1).log zb.ne'
    apply (((A.const_mul (j:ℝ)).add (B.const_mul (m:ℝ))).sub
      (((hasDerivAt_id z).const_mul (3/100)).sub ((hasDerivAt_pow 2 z).const_mul (19/40)))).congr_deriv
    dsimp [y];ring
  have upper : F u ≤ 0 := by
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (continuousOn_of_forall_continuousAt (fun z hz => (der z hz).choose_spec.2.continuousAt))
      (fun z hz => (der z (interior_subset hz)).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun z hz => (der z (interior_subset hz)).choose_spec.2.deriv ▸ (der z (interior_subset hz)).choose_spec.1)
    simpa [F] using anti (show (0:ℝ) ∈ Icc 0 u from ⟨le_rfl,hu⟩) ⟨hu,le_rfl⟩ hu
  have q : (3/100)*u-(19/40)*u^2 ≤ 1/100-(11/25)*u^2 := by
    nlinarith only [sq_nonneg (7*u-3)]
  change (j:ℝ)*Real.log (1+a*u)+(m:ℝ)*Real.log (1-b*u)-_ ≤ 0 at upper
  have r := Real.exp_le_exp.mpr (by linarith only [upper,q] :
    (j:ℝ)*Real.log (1+a*u)+(m:ℝ)*Real.log (1-b*u) ≤ 1/100-(11/25)*u^2)
  obtain ⟨A,B,_⟩ := slope u ⟨hu,le_rfl⟩
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log A, Real.exp_log B,
    show 1/100-(11/25:ℝ)*u^2=1/100+(-(11/25))*u^2 by ring,Real.exp_add] at r
  have E : Real.exp (1/100:ℝ) ≤ 51/50 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/100:ℝ))) (Real.exp_pos (1/100:ℝ)).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    linarith only [hh]
  exact r.trans (mul_le_mul_of_nonneg_right E (Real.exp_pos _).le)

/-- The stationary beta integrand throughout the closed central probability
and displacement strips, for every sample size from 421. -/
theorem stationary_beta_gaussian_shape_wide_421 {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 421 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    {u : ℝ} (hu : 0 ≤ u) (ratio : u ≤ Real.sqrt (n:ℝ)/2) :
    binomialLaplaceIntegrand p n j u ≤ (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) := by
  let N : ℝ := n
  let S := Real.sqrt N
  let σ := Real.sqrt (p*(1-p))
  let a := (1-p)/(σ*S)
  let b := p/(σ*S)
  let m := n-1-j
  let δ := (j:ℝ)-N*p
  have nr : (421:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have np : 0 < N := by linarith only [nr]
  have root : 20 ≤ S := Real.le_sqrt_of_sq_le (by linarith only [nr])
  have sp : 0 < S := by linarith only [root]
  have ss : S^2=N := Real.sq_sqrt np.le
  have v : 239/1000 ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2),hp.1]
  have vs : σ^2=p*(1-p) := Real.sq_sqrt (by linarith only [v])
  have sig : 48/100 ≤ σ := Real.le_sqrt_of_sq_le (by linarith only [v])
  have sg : 0 < σ := by linarith only [sig]
  have pp : 0 < p := by linarith only [hp.1]
  have qq : 0 < 1-p := by linarith only [hp.2]
  have ratio0 : 0 < σ*S := mul_pos sg sp
  have ap : 0 < a := div_pos qq ratio0
  have bp : 0 < b := div_pos pp ratio0
  have jk : j < n := (Nat.cast_lt (α:=ℝ)).mp (by
    change (j:ℝ) < N; nlinarith only [hd.2,nr,hp.2])
  have mm : (m:ℝ) = N-1-(j:ℝ) := by
    dsimp [m,N];rw [Nat.cast_sub (by omega : j ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have ab : a*b=1/N := by
    dsimp [a,b];field_simp [sg.ne',sp.ne',np.ne'];rw [←vs,←ss]
  have L : (j:ℝ)*a-(m:ℝ)*b = (p+δ)/(σ*S) := by
    rw [mm];dsimp [δ,a,b];ring
  -- The lower bound uses t² ≤ 1/4. For the upper bound, shift p by σt.
  have lowD (z : ℝ) (hz : z ∈ Icc 0 u) :
      3/4 ≤ (1+a*z)*(1-b*z) := by
    have q : z^2 ≤ N/4 := by
      have q := pow_le_pow_left₀ hz.1 (hz.2.trans ratio) 2
      change z^2 ≤ (S/2)^2 at q
      rw [div_pow,ss] at q;linarith only [q]
    have ab' : a*b*z^2 ≤ 1/4 := by rw [ab,one_div,inv_mul_eq_div,div_le_iff₀ np];linarith only [q]
    have cmp : b ≤ a := div_le_div_of_nonneg_right (by linarith only [hp.2]) ratio0.le
    nlinarith only [ab',mul_le_mul_of_nonneg_right cmp hz.1]
  have ax (z : ℝ) : a*z=σ*z/(p*S) := by dsimp [a];field_simp [pp.ne',sg.ne',sp.ne'];linear_combination -z*vs
  have bx (z : ℝ) : b*z=σ*z/((1-p)*S) := by dsimp [b];field_simp [qq.ne',sg.ne',sp.ne'];linear_combination -z*vs
  have hiD (z : ℝ) : 4*(p*(1-p))*((1+a*z)*(1-b*z)) ≤ 1 := by
    have a' : p*(1+a*z)=p+σ*z/S := by rw [ax];field_simp [pp.ne',sp.ne']
    have b' : (1-p)*(1-b*z)=1-p-σ*z/S := by rw [bx];field_simp [qq.ne',sp.ne']
    rw [show 4*(p*(1-p))*((1+a*z)*(1-b*z)) = 4*(p*(1+a*z))*((1-p)*(1-b*z)) by ring,a',b']
    nlinarith only [sq_nonneg (2*(p+σ*z/S)-1)]
  have bound : (1+a*u)^j*(1-b*u)^m ≤ (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) := by
    apply gaussian_of_log_slope hu
    intro z hz
    let D := (1+a*z)*(1-b*z)
    have dlo : 3/4 ≤ D := lowD z hz
    have dp : 0 < D := by linarith only [dlo]
    have za : 0 < 1+a*z := by positivity [hz.1]
    have zb : 0 < 1-b*z := pos_of_mul_pos_right dp za.le
    let y := (j:ℝ)*a/(1+a*z)-(m:ℝ)*b/(1-b*z)
    -- The derivative numerator simplifies using j+m = n-1 and ab = 1/n.
    have hId : y*D=(p+δ)/(σ*S)-(1-1/N)*z := by
      calc
        y*D = (j:ℝ)*a*(1-b*z)-(m:ℝ)*b*(1+a*z) := by
          dsimp [y,D]
          rw [sub_mul,show (1+a*z)*(1-b*z)=(1-b*z)*(1+a*z) by ring]
          field_simp [za.ne',zb.ne', show 1-z*b≠0 by simpa only [mul_comm] using zb.ne']
        _ = ((j:ℝ)*a-(m:ℝ)*b)-((j:ℝ)+(m:ℝ))*(a*b)*z := by ring
        _ = _ := by rw [L,ab,mm];field_simp [np.ne'];ring
    have hi : y ≤ 3/100-(19/20)*z := by
      have l : (p+δ)/(σ*S) ≤ 9/400 := (div_le_iff₀ ratio0).2
        (by dsimp [δ];linarith only [hd.2,hp.2,mul_le_mul sig root (by norm_num) sg.le])
      have coef : 19/20*D ≤ 1-1/N := by
        have invN : 1/N ≤ 1/421 := one_div_le_one_div_of_le (by norm_num) nr
        have pc := hiD z
        have DD := mul_le_mul_of_nonneg_right v dp.le
        change _*D ≤ 1 at pc
        nlinarith only [pc,DD,invN]
      apply (le_of_mul_le_mul_right (a:=D) ?_ dp)
      nlinarith only [hId,l,dlo,mul_le_mul_of_nonneg_right coef hz.1]
    exact ⟨za,zb,hi⟩
  rw [ax,bx] at bound
  exact bound

/-- The nineteen-row specialization of the Gaussian envelope. -/
theorem stationary_beta_gaussian_shape_421 {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 421 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    {u : ℝ} (hu : 0 ≤ u) (ratio : u ≤ Real.sqrt (n:ℝ)/2) :
    binomialLaplaceIntegrand p n j u ≤ (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) :=
  stationary_beta_gaussian_shape_wide_421 ⟨hp.1,by linarith only [hp.2]⟩ hn hd hu ratio

end BerryEsseen

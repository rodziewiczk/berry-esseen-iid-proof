module

public import BerryEsseen.Probability.BinaryEndpointScore
public import BerryEsseen.Analysis.BinomialSecondOrder
import all BerryEsseen.Analysis.BinomialSecondOrder

/-! # The binomial score across the three Esseen probability rows

The first-order approximation can equal the sharp constant. After multiplying
by the index, the loss in the second-order term must pay for an error of order
`1 / √n`. The one-sided integral estimate retains the signs of the log remainder
and the quartic term. We keep the square in the exact formula for the deficit and bound
the error on seventeen closed intervals of count displacement. The intervals are
narrowest near the minimum of that square, around `k - np = -0.32`.
-/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen

private def mag (l u : ℝ) := max (-l) u
private def dist (l u : ℝ) := max 0 (max l (-u))

private theorem interval_abs {l x u : ℝ} (h : x ∈ Icc l u) :
    dist l u ≤ |x| ∧ |x| ≤ mag l u := by
  constructor
  · exact max_le (abs_nonneg x) (max_le (h.1.trans (le_abs_self x))
      ((neg_le_neg h.2).trans (neg_le_abs x)))
  · exact abs_le.mpr ⟨by have := le_max_left (-l) u; unfold mag; linarith only [this,h.1],
      h.2.trans (le_max_right _ _)⟩

-- 6 d(d+1) + 1 - v = 6(d+1/2)² - 1/2 - v, with v=p(1-p).
private def lpCap (l u : ℝ) :=
  mag (6*(dist (l+1/2) (u+1/2))^2-1/2-243916/1000000)
      (6*(mag (l+1/2) (u+1/2))^2-1/2-242944/1000000) / (12*(242944/1000000))

private def criticalBox (lo hi : ℝ) : SecondOrderBoxCert where
  p_lo := 416/1000
  p_hi := 422/1000
  d_lo := lo
  d_hi := hi
  a1_num := mag (416/1000+lo) (422/1000+hi)
  d_abs := mag lo hi
  d1_abs := mag (1+lo) (1+hi)
  v_lo := 242944/1000000
  s_lo := 49289/100000
  s_hi := 49388/100000
  rho_lo := 1037/1000
  skew_hi := 168/1000
  p3q3_hi := 27117/100000
  p2q2_hi := 51412/100000
  LP2_hi := lpCap lo hi

private theorem critical_variance {p : ℝ} (hp : p ∈ Icc (416/1000:ℝ) (422/1000)) :
    p*(1-p) ∈ Icc (242944/1000000:ℝ) (243916/1000000) := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1)
      (show 0 ≤ 1-416/1000-p by linarith only [hp.2])]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2)
      (show 0 ≤ 1-422/1000-p by linarith only [hp.2])]

private theorem criticalBox_valid {lo hi : ℝ} (hl : -2 ≤ lo)
    (hu : hi ≤ 2) (hLP : lpCap lo hi ≤ 20) (hc : (criticalBox lo hi).coreErr ≤ 20000) :
    (criticalBox lo hi).Valid := by
  refine ⟨by norm_num [criticalBox], by norm_num [criticalBox], by norm_num [criticalBox],
    by norm_num [criticalBox], by norm_num [criticalBox], by norm_num [criticalBox],
    by norm_num [criticalBox], ?_, ?_, hLP, hc, ?_, ?_, ?_⟩
  · exact max_le (by linarith only [hl]) hu
  · exact max_le (by linarith only [hl]) (by linarith only [hu])
  · intro p hp
    change p ∈ Icc (416/1000:ℝ) (422/1000) at hp
    have v := critical_variance hp
    have hv : 0 < p*(1-p) := by linarith only [v.1]
    have hs : Real.sqrt (p*(1-p)) ≤ 49388/100000 := (Real.sqrt_le_left (by norm_num)).2
      (by linarith only [v.2])
    have sumsq : p^2+(1-p)^2 = 1-2*(p*(1-p)) := by ring
    have r : 1037/1000 ≤ rhoB p := by
      rw [rhoB_eq_sq_add_sq_div_sqrt, le_div_iff₀ (Real.sqrt_pos.mpr hv)]
      linarith only [hs, sumsq, v.2]
    dsimp [criticalBox]
    refine ⟨v.1, by linarith only [v.2], r, abs_le.mpr ⟨by linarith only [hp.2],by linarith only [hp.1]⟩,
      ?_, by linarith only [sumsq,v.1]⟩
    linarith only [show p^3+(1-p)^3 = 1-3*(p*(1-p)) by ring, v.1]
  · intro d hd
    change d ∈ Icc lo hi at hd
    exact ⟨(interval_abs hd).2, (interval_abs (show 1+d ∈ Icc (1+lo) (1+hi) from
      ⟨by linarith only [hd.1], by linarith only [hd.2]⟩)).2⟩
  · intro p hp d hd
    change p ∈ Icc (416/1000:ℝ) (422/1000) at hp
    change d ∈ Icc lo hi at hd
    refine ⟨(interval_abs (show p+d ∈ Icc (416/1000+lo) (422/1000+hi) from
      ⟨add_le_add hp.1 hd.1, add_le_add hp.2 hd.2⟩)).2, ?_⟩
    have v := critical_variance hp
    obtain ⟨low,high⟩ := interval_abs (show d+1/2 ∈ Icc (lo+1/2) (hi+1/2) from
      ⟨by linarith only [hd.1],by linarith only [hd.2]⟩)
    have sqlo := pow_le_pow_left₀ (show 0 ≤ dist _ _ from le_max_left 0 _) low 2
    have sqhi := pow_le_pow_left₀ (abs_nonneg _) high 2
    rw [sq_abs] at sqlo sqhi
    have h := (interval_abs (show 6*d*(d+1)+1-p*(1-p) ∈
      Icc (6*(dist (lo+1/2) (hi+1/2))^2-1/2-243916/1000000)
        (6*(mag (lo+1/2) (hi+1/2))^2-1/2-242944/1000000) from
      ⟨by linarith only [sqlo,v.2],by linarith only [sqhi,v.1]⟩)).2
    change |binomialPrefactorLP2 p d| ≤ lpCap lo hi
    unfold binomialPrefactorLP2 lpCap
    rw [abs_div,abs_neg,abs_of_pos (by linarith only [v.1] : 0 < 12*p*(1-p))]
    exact div_le_div₀ ((abs_nonneg _).trans h) h (by norm_num) (by linarith only [v.1])

private def deficitFloor (lo hi : ℝ) :=
  (4950/1000000 + (dist (581/1000*lo+179/1000) (581/1000*hi+195/1000))^2/2) / (584/1000)

private theorem critical_deficit {p d lo hi : ℝ} (hp : p ∈ Icc (416/1000:ℝ) (422/1000))
    (hd : d ∈ Icc lo hi) (hl : -2 ≤ lo) (hu : hi ≤ 2) :
    deficitFloor lo hi ≤ binomialSecondOrderDeficit p d := by
  let t := p - 416/1000
  have ht : 0 ≤ t := sub_nonneg.mpr hp.1
  have htupper : t ≤ 6/1000 := by dsimp [t]; linarith only [hp.2]
  have hdisc : (4950/1000000:ℝ) ≤ (-7+130*p-165*p^2+50*p^3-23*p^4)/4320 := by
    rw [show p = 416/1000+t by dsimp [t]; ring]
    linarith only [ht, pow_le_pow_left₀ ht htupper 2, pow_nonneg ht 3, pow_le_pow_left₀ ht htupper 4]
  let L := (1-p)*d+(5-7*p+p^2)/12
  have diff : L - (581/1000*d + (5-7*(419/1000)+(419/1000:ℝ)^2)/12) =
      (p-419/1000)*((p+419/1000-7)/12-d) := by dsimp [L]; ring
  have e₁ : |p-419/1000| ≤ 3/1000 := abs_le.mpr
    ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have e₂ : |(p+419/1000-7)/12-d| ≤ 26/10 := abs_le.mpr
    ⟨by linarith only [hp.1,hd.2,hu], by linarith only [hp.2,hd.1,hl]⟩
  have e := mul_le_mul e₁ e₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul, ← diff, abs_le] at e
  have bounds : L ∈ Icc (581/1000*lo+179/1000) (581/1000*hi+195/1000) :=
    ⟨by linarith only [e.1,hd.1], by linarith only [e.2,hd.2]⟩
  have sqlo := pow_le_pow_left₀ (show 0 ≤ dist _ _ from le_max_left 0 _) (interval_abs bounds).1 2
  rw [sq_abs] at sqlo
  have hsq := one_sub_mul_binomialSecondOrderDeficit p d
  change (1-p)*binomialSecondOrderDeficit p d = L^2/2 + _ at hsq
  have dpos : 0 ≤ binomialSecondOrderDeficit p d :=
    (binomialSecondOrderDeficit_ge_three_thousandths
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ d).trans' (by norm_num)
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 584/1000)).2
  linarith only [sqlo,hsq,hdisc,mul_le_mul_of_nonneg_right
    (show 1-p ≤ 584/1000 by linarith only [hp.1]) dpos]

/-- Consecutive closed cells cover even the shared dyadic endpoints. -/
private theorem bracket (f : ℕ → ℝ) (m : ℕ) {x : ℝ} (lower : f 0 ≤ x) (upper : x ≤ f (m+1)) :
    ∃ i ≤ m, x ∈ Icc (f i) (f (i+1)) := by
  induction m with
  | zero => exact ⟨0,le_rfl,lower,upper⟩
  | succ m ih =>
    by_cases h : x ≤ f (m+1)
    · obtain ⟨i,le,mem⟩ := ih h
      exact ⟨i,by omega,mem⟩
    · exact ⟨m+1,le_rfl,(le_of_not_ge h),upper⟩

private def cut : ℕ → ℝ
  | 0 => -2 | 1 => -1 | 2 => -3/4 | 3 => -1/2 | 4 => -7/16 | 5 => -3/8
  | 6 => -11/32 | 7 => -5/16 | 8 => -19/64 | 9 => -9/32 | 10 => -17/64 | 11 => -1/4
  | 12 => -3/16 | 13 => -1/8 | 14 => 0 | 15 => 1/2 | 16 => 1 | _ => 2

private abbrev upperError (B : SecondOrderBoxCert) := B.upperScoreErr (B.coreErr true)

set_option maxHeartbeats 600000 in
private theorem critical_cells (i : Fin 17) :
    let l := cut i.val; let u := cut (i.val+1); let B := criticalBox l u;
    -2 ≤ l ∧ u ≤ 2 ∧ lpCap l u ≤ 20 ∧ B.coreErr ≤ 20000 ∧
      0 ≤ B.coreErr true ∧ 0 ≤ upperError B ∧
      upperError B/291 + 1/10000 < deficitFloor l u / (316/1000) ∧
      upperError B/316 + 1/500 < deficitFloor l u / (316/1000) := by
  fin_cases i <;> norm_num [cut,criticalBox,deficitFloor,lpCap,mag,dist,
    upperError, SecondOrderBoxCert.upperScoreErr,SecondOrderBoxCert.coreErr,prefactorErrConst]

private theorem critical_binomial_atom_of_cells {n k : ℕ} (hn : 85000 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (416/1000:ℝ) (422/1000)) (phase : |(k:ℝ)-n*p| ≤ 2)
    {scale debit : ℝ} (positive : 0 < scale) (root : scale ≤ Real.sqrt (n:ℝ))
    (estimates : ∀ i : Fin 17,
      let l := cut i.val; let u := cut (i.val+1);
      upperError (criticalBox l u)/scale + debit < deficitFloor l u / (316/1000)) :
    binaryRightScore p n k < esseenConstant - debit/(n:ℝ) := by
  let d := (k:ℝ)-n*p
  obtain ⟨j,hj,cell⟩ := bracket cut 16 (x := d) (abs_le.mp phase).1 (abs_le.mp phase).2
  let l := cut j
  let u := cut (j+1)
  let B := criticalBox l u
  obtain ⟨hl,hu,lp,core,hcorePos,error₀,_⟩ := critical_cells ⟨j, by omega⟩
  have margin := estimates ⟨j, by omega⟩
  have valid : B.Valid := criticalBox_valid hl hu lp core
  have integral := binomialLaplaceIntegrand_sub_modelPoly3_integral_le_upper B valid hp hn cell
  have expansion := positiveCdfScore_sub_secondOrder_le_of_core B valid hp hn cell hcorePos integral
  have nr : (85000:ℝ) ≤ n := by exact_mod_cast hn
  have npos : 0 < (n:ℝ) := by linarith
  change 0 ≤ upperError B at error₀
  have bound := div_le_div_of_nonneg_left error₀
    (by positivity : 0 < (n:ℝ)*scale) (mul_le_mul_of_nonneg_left root npos.le)
  have v := critical_variance hp
  let den := Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)
  have pos : 0 < den := by dsimp [den]; positivity [hp.1.trans_lt' (by norm_num : (0:ℝ)<416/1000),
    (show 0 < 1-p by linarith only [hp.2])]
  have hden : den ≤ 316/1000 := by
    have hpi : Real.sqrt (2*Real.pi) ≤ 251/100 := (Real.sqrt_le_left (by norm_num)).2
      (by linarith only [certConstPi_upper])
    have hs : p^2+(1-p)^2 ≤ 51412/100000 := by
      linarith only [v.1, show p^2+(1-p)^2=1-2*(p*(1-p)) by ring]
    have prod := mul_le_mul (mul_le_mul hpi v.2 (by linarith only [v.1])
      (by norm_num : (0:ℝ) ≤ 251/100)) hs (by positivity) (by norm_num)
    dsimp [den]; linarith only [prod]
  have hd0 := critical_deficit hp cell hl hu
  have floor₀ : 0 ≤ deficitFloor l u := by unfold deficitFloor; positivity
  have reserve := div_le_div₀ (floor₀.trans hd0) hd0 pos hden
  have hk : k ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [(abs_le.mp phase).2,mul_le_mul_of_nonneg_left hp.2 npos.le,nr]
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  rw [positiveCdfScore_bernoulli_atom p hpI n (by omega) k hk] at expansion
  change binaryRightScore p n k - (binomialFirstOrderCoeff p -
    binomialSecondOrderDeficit p d / den / (n:ℝ)) ≤ _ at expansion
  rw [show upperError B/((n:ℝ)*scale) = (upperError B/scale)/(n:ℝ) by ring] at bound
  have scaled := div_lt_div_of_pos_right margin npos
  change (upperError B/scale+debit)/(n:ℝ) < _ at scaled
  rw [add_div] at scaled
  linarith only [expansion,bound,scaled,div_le_div_of_nonneg_right reserve npos.le,
    binomialFirstOrderCoeff_le_esseenConstant p]

/-- Uniform positive closed-CDF reserve at every central count in all three
probability rows reached by the floor-47 acquisition. -/
theorem threeRow_binomial_atom_reserve_from_85000 {n k : ℕ} (hn : 85000 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (416/1000:ℝ) (422/1000)) (phase : |(k:ℝ)-n*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/10000:ℝ)/n := by
  have nr : (85000:ℝ) ≤ n := by exact_mod_cast hn
  exact critical_binomial_atom_of_cells hn hp phase (scale := 291) (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith only [nr])) (fun i => (critical_cells i).2.2.2.2.2.2.1)

/-- At 100,000 the same cells give the larger debit 1/(500n). -/
theorem threeRow_binomial_atom_full_reserve_from_100000 {n k : ℕ} (hn : 100000 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (416/1000:ℝ) (422/1000)) (phase : |(k:ℝ)-n*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/500:ℝ)/n := by
  have nr : (100000:ℝ) ≤ n := by exact_mod_cast hn
  exact critical_binomial_atom_of_cells (by omega) hp phase (scale := 316) (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith only [nr])) (fun i => (critical_cells i).2.2.2.2.2.2.2)

theorem critical_binomial_atom_reserve_from_400000 {n k : ℕ} (hn : 400000 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (418/1000:ℝ) (420/1000)) (phase : |(k:ℝ)-n*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/10000:ℝ)/n :=
  threeRow_binomial_atom_reserve_from_85000 (by omega) ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ phase

theorem critical_binomial_atom_full_reserve_from_450000 {n k : ℕ} (hn : 450000 ≤ n) {p : ℝ}
    (hp : p ∈ Icc (418/1000:ℝ) (420/1000)) (phase : |(k:ℝ)-n*p| ≤ 2) :
    binaryRightScore p n k < esseenConstant - (1/500:ℝ)/n :=
  threeRow_binomial_atom_full_reserve_from_100000 (by omega) ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ phase

end BerryEsseen

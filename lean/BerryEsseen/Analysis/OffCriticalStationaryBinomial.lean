module

public import BerryEsseen.Analysis.BinomialSecondOrder
public import BerryEsseen.Probability.BinaryEndpointScore
import all BerryEsseen.Analysis.BinomialSecondOrder

/-! # Binomial scores outside the critical probability rows

The first-order coefficient loses a fixed multiple of the squared distance
from the Esseen probability. At sample sizes from 85000 this loss is enough
outside the three adjacent rows $[0.416,0.422]$. From 400000 the same
comparison reaches the endpoints of the single row $[0.418,0.420]$.
On each probability band we split the phase at $4/5$. The first-order loss
pays the full error on the lower phase box, and the second-order deficit
pays part of the error on the upper box. -/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen


private structure PhaseLimits where
  lo : ℝ
  hi : ℝ
  a : ℝ
  d : ℝ
  e : ℝ
  lp : ℝ

private def wideBox (z : PhaseLimits) : SecondOrderBoxCert where
  p_lo := 199/500
  p_hi := 109/250
  d_lo := z.lo
  d_hi := z.hi
  a1_num := z.a
  d_abs := z.d
  d1_abs := z.e
  LP2_hi := z.lp
  v_lo := 239/1000
  s_lo := 488/1000
  s_hi := 1/2
  rho_lo := 1
  skew_hi := 205/1000
  p3q3_hi := 283/1000
  p2q2_hi := 522/1000

private def below : PhaseLimits := ⟨-2, 4/5, 1605/1000, 2, 9/5, 5⟩
private def above : PhaseLimits := ⟨4/5, 2, 244/100, 2, 3, 14⟩

private theorem wideBox_valid (z : PhaseLimits) (bounds : z.d ≤ 2 ∧ z.e ≤ 3 ∧ 1 ≤ z.lp ∧ z.lp ≤ 20)
    (core : (wideBox z).coreErr ≤ 20000)
    (phase : ∀ x ∈ Icc z.lo z.hi, |x| ≤ z.d ∧ |1+x| ≤ z.e)
    (mixed : ∀ p ∈ Icc (199/500:ℝ) (109/250), ∀ x ∈ Icc z.lo z.hi, |p+x| ≤ z.a)
    (quad : ∀ x ∈ Icc z.lo z.hi, 6*x*(x+1) + 1-239/1000 ≤ 12*(239/1000)*z.lp) :
    (wideBox z).Valid := by
  refine ⟨by norm_num [wideBox], by norm_num [wideBox], by norm_num [wideBox],
    by norm_num [wideBox], by norm_num [wideBox], by norm_num [wideBox],
    by norm_num [wideBox], bounds.1, bounds.2.1, bounds.2.2.2, core, ?_, phase, ?_⟩
  · intro p hp
    dsimp [wideBox] at hp ⊢
    have v : 239/1000 ≤ p*(1-p) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-199/500-p by linarith only [hp.2])]
    have v' : p*(1-p) ≤ (1/2)^2 := by nlinarith only [sq_nonneg (p-1/2)]
    have root : Real.sqrt (p*(1-p)) ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).2 v'
    have root_pos : 0 < Real.sqrt (p*(1-p)) := Real.sqrt_pos.mpr (by linarith only [v])
    have hρ : 1 ≤ rhoB p := by
      rw [rhoB_eq_sq_add_sq_div_sqrt, le_div_iff₀ root_pos]
      nlinarith only [root, sq_nonneg (p-1/2)]
    exact ⟨v,v',hρ,abs_le.mpr ⟨by linarith only [hp.2], by linarith only [hp.1]⟩,
      by linarith only [v, show p^3+(1-p)^3=1-3*(p*(1-p)) by ring],
      by linarith only [v, show p^2+(1-p)^2=1-2*(p*(1-p)) by ring]⟩

  · intro p hp x hx
    refine ⟨mixed p hp x hx, ?_⟩
    change |binomialPrefactorLP2 p x| ≤ z.lp
    have v : 239/1000 ≤ p*(1-p) := by
      change 199/500 ≤ p ∧ p ≤ 109/250 at hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-199/500-p by linarith only [hp.2])]
    have v' : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
    have low := mul_le_mul_of_nonneg_right (show 12*(239/1000) ≤ 12*p*(1-p) by linarith only [v])
      (show 0 ≤ z.lp by linarith only [bounds.2.2.1])
    unfold binomialPrefactorLP2
    rw [abs_div, abs_neg, abs_of_pos (by linarith only [v] : 0 < 12*p*(1-p)), div_le_iff₀ (by linarith only [v]), abs_le]
    constructor <;> linarith only [sq_nonneg (x+1/2),quad x hx,v,v',low,bounds.2.2.1]

private theorem below_valid : (wideBox below).Valid := by
  apply wideBox_valid
  · norm_num [below]
  · norm_num [wideBox, below, SecondOrderBoxCert.coreErr]
  · intro x hx
    dsimp [below] at hx ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hx.1,hx.2]
  · intro p hp x hx
    dsimp [below] at hx ⊢
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hx.1,hx.2]
  · intro x hx
    dsimp [below] at hx ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),hx.1]

private theorem above_valid : (wideBox above).Valid := by
  apply wideBox_valid
  · norm_num [above]
  · norm_num [wideBox, above, SecondOrderBoxCert.coreErr]
  · intro x hx
    dsimp [above] at hx ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hx.1,hx.2]
  · intro p hp x hx
    dsimp [above] at hx ⊢
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2,hx.1,hx.2]
  · intro x hx
    dsimp [above] at hx ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),hx.2]

private theorem reserve_of_distance {p d cap r : ℝ}
    (cost : d^2 ≤ (p-pstar)^2) (denom_hi : p^2+(1-p)^2 ≤ cap)
    (hr : 0 ≤ r) (price : r*(3*(251/100)*cap) ≤ 6*d^2) :
    binomialFirstOrderCoeff p ≤ esseenConstant - r := by
  have denom_pos : 0 < p^2+(1-p)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have root_hi : Real.sqrt (2*Real.pi) ≤ 251/100 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith only [Real.pi_lt_d4])
  have denominator := mul_le_mul (show 3*Real.sqrt (2*Real.pi) ≤ 3*(251/100) by linarith only [root_hi])
    denom_hi denom_pos.le (by norm_num)
  have numerator := mul_le_mul (show (6:ℝ) ≤ 3+Real.sqrt 10 by linarith only [certConstSqrt10_lower])
    cost (sq_nonneg _) (by positivity)
  have h : r ≤ (3+Real.sqrt 10)*(p-pstar)^2 /
      (3*Real.sqrt (2*Real.pi)*(p^2+(1-p)^2)) := by
    rw [le_div_iff₀ (by positivity)]
    exact ((mul_le_mul_of_nonneg_left denominator hr).trans price).trans numerator
  linarith only [h,esseenConstant_sub_binomialFirstOrderCoeff p]

private theorem square_distance {p d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ pstar-p ∨ d ≤ p-pstar) : d^2 ≤ (p-pstar)^2 := by
  rcases h with hl | hr
  · linarith only [pow_le_pow_left₀ hd hl 2]
  · exact pow_le_pow_left₀ hd hr 2

private theorem off_row_reserve {p : ℝ} (hp : p ∈ Icc (199/500:ℝ) (109/250))
    (off : p ≤ 418/1000 ∨ 420/1000 ≤ p) :
    binomialFirstOrderCoeff p ≤ esseenConstant - 1/1000000 := by
  apply reserve_of_distance (d:=85/100000) (cap:=53/100)
  · apply square_distance (by norm_num)
    unfold pstar
    rcases off with h | h
    · exact Or.inl (by linarith only [h,certConstSqrt10_upper])
    · exact Or.inr (by linarith only [h,certConstSqrt10_lower])
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2), hp.1, hp.2]
  · norm_num
  · norm_num

private theorem off_three_row_reserve {p : ℝ} (hp : p ∈ Icc (199/500:ℝ) (109/250))
    (off : p ≤ 416/1000 ∨ 422/1000 ≤ p) :
    binomialFirstOrderCoeff p ≤ esseenConstant - 1/85000 := by
  apply reserve_of_distance (d:=285/100000) (cap:=53/100)
  · apply square_distance (by norm_num)
    unfold pstar
    rcases off with h | h
    · exact Or.inl (by linarith only [h,certConstSqrt10_upper])
    · exact Or.inr (by linarith only [h,certConstSqrt10_lower])
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2),hp.1,hp.2]
  · norm_num
  · norm_num

private theorem outside_reserve {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    (off : p ≤ 199/500 ∨ 109/250 ≤ p) :
    binomialFirstOrderCoeff p ≤ esseenConstant - 1/3050 := by
  apply reserve_of_distance (d:=17/1000) (cap:=17/25)
  · apply square_distance (by norm_num)
    unfold pstar
    rcases off with h | h
    · exact Or.inl (by linarith only [h,certConstSqrt10_upper])
    · exact Or.inr (by linarith only [h,certConstSqrt10_lower])
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  · norm_num
  · norm_num

private theorem positive_phase_deficit {p x : ℝ} (hp : p ∈ Icc (199/500:ℝ) (109/250))
    (hx : 4/5 ≤ x) :
    1 ≤ binomialSecondOrderDeficit p x /
      (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hq0 : 0 < 1-p := by linarith only [hp.2]
  have D : 67/200 ≤ binomialSecondOrderDeficit p x := by
    have u := mul_le_mul (show (14/25:ℝ) ≤ 1-p by linarith only [hp.2])
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hx 2) (by positivity) (by positivity)
    have v := mul_le_mul (show 97/50 ≤ 5-7*p+p^2 by linarith only [hp.2,sq_nonneg p]) hx
      (by norm_num) (by linarith only [hp.2, sq_nonneg p])
    unfold binomialSecondOrderDeficit
    linarith only [u,v,hp.2,sq_nonneg p,show 0 ≤ p^3 by positivity]
  have hp2 : p^2+(1-p)^2 ≤ 53/100 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2), hp.1, hp.2]
  have hr := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 251/100)).2 (by linarith only [Real.pi_lt_d4] : 2*Real.pi ≤ (251/100)^2)
  have hden := mul_le_mul (mul_le_mul hr (show p*(1-p) ≤ 1/4 by nlinarith only [sq_nonneg (p-1/2)]) (by positivity) (by norm_num)) hp2 (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith only [D,hden]

private theorem compare_box (B : SecondOrderBoxCert) (V : B.Valid)
    {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi) {n k : ℕ} (hn : 85000 ≤ n) (hk : k ≤ n)
    (hx : (k:ℝ)-(n:ℝ)*p ∈ Icc B.d_lo B.d_hi) {b d r s : ℝ} (hs : 0 < s) (hsq : s^2 ≤ (n:ℝ))
    (hB : B.scoreErr ≤ b) (hb : 0 ≤ b)
    (hD : d ≤ binomialSecondOrderDeficit p ((k:ℝ)-(n:ℝ)*p) /
      (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)))
    (hfirst : binomialFirstOrderCoeff p ≤ esseenConstant - r/(n:ℝ)) (hgap : b/s-d < r-1/500) :
    binaryRightScore p n k < esseenConstant - (1/500)/(n:ℝ) := by
  have hN : (85000:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith only [hN]
  have hS : s ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hsq
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1,V.1],by linarith only [hp.2,V.2.2.1]⟩
  have box := (abs_le.mp (abs_positiveCdfScore_sub_secondOrder_of_box B V hp hn hx)).2
  rw [positiveCdfScore_bernoulli_atom p ip n (by omega) k hk] at box
  have E : B.scoreErr/((n:ℝ)*Real.sqrt n) ≤ (b/s)/(n:ℝ) := by
    rw [mul_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact (div_le_div_of_nonneg_right hB (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hb hs hS)
  have improvement := div_lt_div_of_pos_right hgap hpos
  rw [sub_div,sub_div] at improvement
  linarith only [improvement, E, box, div_le_div_of_nonneg_right hD hpos.le, hfirst]

private theorem compare_off_region {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 85000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2) {s r : ℝ}
    (hs : 0 < s) (hsq : s^2 ≤ (n:ℝ))
    (bandLoss : p ∈ Icc (199/500:ℝ) (109/250) → binomialFirstOrderCoeff p ≤ esseenConstant - r/(n:ℝ))
    (lowPrice : 180/s < r-1/500) (highPrice : 548/s-1 < r-1/500) :
    binaryRightScore p n k < esseenConstant - (1/500)/(n:ℝ) := by
  have hN : (85000:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith only [hN]
  have hk : k ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    linarith only [(abs_le.mp hδ).2, mul_le_mul_of_nonneg_left hp.2 hpos.le,hN]
  have D : 0 ≤ binomialSecondOrderDeficit p ((k:ℝ)-(n:ℝ)*p) /
      (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) := by
    have h := binomialSecondOrderDeficit_ge_three_thousandths hp ((k:ℝ)-(n:ℝ)*p)
    positivity [show 0 ≤ binomialSecondOrderDeficit p ((k:ℝ)-(n:ℝ)*p) by linarith only [h],
      show 0 < p by linarith only [hp.1],show 0 < 1-p by linarith only [hp.2]]
  by_cases band : p ∈ Icc (199/500:ℝ) (109/250)
  · have first := bandLoss band
    rcases le_total ((k:ℝ)-(n:ℝ)*p) (4/5) with low | high
    · apply compare_box (wideBox below) below_valid band hn hk ⟨(abs_le.mp hδ).1, low⟩ (s:=s) hs hsq (b:=180) (d:=0) (r:=r)
      · norm_num [wideBox,below,SecondOrderBoxCert.scoreErr,SecondOrderBoxCert.coreErr,prefactorErrConst]
      · norm_num
      · exact D
      · exact first
      · simpa only [sub_zero] using lowPrice
    · apply compare_box (wideBox above) above_valid band hn hk ⟨high, (abs_le.mp hδ).2⟩ (s:=s) hs hsq (b:=548) (d:=1) (r:=r)
      · norm_num [wideBox,above,SecondOrderBoxCert.scoreErr,SecondOrderBoxCert.coreErr,prefactorErrConst]
      · norm_num
      · exact positive_phase_deficit band high
      · exact first
      · exact highPrice
  · have out : p ≤ 199/500 ∨ 109/250 ≤ p := by
      rcases le_total p (199/500) with hl | hl
      · exact Or.inl hl
      · exact Or.inr (le_of_not_ge fun hr => band ⟨hl,hr⟩)
    apply compare_box outerBoxCert outerBoxCert_valid hp hn hk (abs_le.mp hδ) (s:=291) (by norm_num) (by linarith only [hN]) (b:=8000) (d:=0) (r:=111/4)
    · norm_num [outerBoxCert,SecondOrderBoxCert.scoreErr,SecondOrderBoxCert.coreErr,prefactorErrConst]
    · norm_num
    · exact D
    · have h : (111/4)/(n:ℝ) ≤ 1/3050 := (div_le_iff₀ hpos).2 (by linarith only [hN])
      linarith only [h,outside_reserve hp out]
    · norm_num

/-- At every central atom, the score is strictly below the Esseen constant outside
the open middle probability row. This includes both endpoints and both signs of the phase. -/
theorem offCritical_binomial_atom_lt_sub_from_400000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 400000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2)
    (off : p ≤ 418/1000 ∨ 420/1000 ≤ p) :
    binaryRightScore p n k < esseenConstant - (1/500)/(n:ℝ) := by
  have hN : (400000:ℝ) ≤ n := by exact_mod_cast hn
  apply compare_off_region hp (by omega) hδ (s:=632) (r:=2/5) (by norm_num)
    (by linarith only [hN]) _ (by norm_num) (by norm_num)
  intro band
  have h : (2/5)/(n:ℝ) ≤ 1/1000000 := (div_le_iff₀ (by linarith only [hN])).2 (by linarith only [hN])
  linarith only [h,off_row_reserve band off]

/-- The leading coefficient pays the expansion error outside the three adjacent
probability rows. The second-order term also contributes on the upper phase box. -/
theorem offThreeRow_binomial_atom_full_reserve_from_85000 {p : ℝ} (hp : p ∈ Icc (1/5:ℝ) (4/5))
    {n k : ℕ} (hn : 85000 ≤ n) (hδ : |(k:ℝ)-(n:ℝ)*p| ≤ 2)
    (off : p ≤ 416/1000 ∨ 422/1000 ≤ p) :
    binaryRightScore p n k < esseenConstant - (1/500)/(n:ℝ) := by
  have hN : (85000:ℝ) ≤ n := by exact_mod_cast hn
  apply compare_off_region hp hn hδ (s:=291) (r:=1) (by norm_num)
    (by linarith only [hN]) _ (by norm_num) (by norm_num)
  intro band
  have h : 1/(n:ℝ) ≤ 1/85000 := (div_le_iff₀ (by linarith only [hN])).2 (by linarith only [hN])
  linarith only [h,off_three_row_reserve band off]

end BerryEsseen

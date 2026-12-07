module

public import BerryEsseen.Analysis.StationaryShortBand
public import BerryEsseen.Analysis.StationaryBinomialReserve
import all BerryEsseen.Analysis.BinomialSecondOrder
import all BerryEsseen.Analysis.StationaryBinomialReserve

/-! # Turning a stationary integral bound into a score reserve

On one probability cell the leading coefficient loses at least 7/5 times
the squared distance from the critical probability. The quadratic deficit
gives a further 0.025/n throughout the band, including the critical cell. -/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen.StationaryPanels

/-- The endpoint variance bounds enclose the actual inverse standard
deviation everywhere in a probability interval below one half. -/
theorem lower_cell_sigma_mem (B : LowBox) (valid : B.SigmaValid)
    (lo : 398 ≤ B.pLo) (hi : B.pHi ≤ 436) {p : ℝ}
    (hp : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000)) :
    B.sigma.mem (1/Real.sqrt (p*(1-p))) := by
  let l := (B.pLo:ℝ)/1000
  let h := (B.pHi:ℝ)/1000
  let a := (B.sLo:ℝ)/10000
  let b := (B.sHi:ℝ)/10000
  have l₀ : 398/1000 ≤ l := by
    dsimp [l]
    exact div_le_div_of_nonneg_right (show (398:ℝ) ≤ B.pLo by exact_mod_cast lo) (by norm_num)
  have h₁ : h ≤ 436/1000 := by
    dsimp [h]
    exact div_le_div_of_nonneg_right (show (B.pHi:ℝ) ≤ 436 by exact_mod_cast hi) (by norm_num)
  change l ≤ p ∧ p ≤ h at hp
  have vₗ : l*(1-l) ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-p-l by linarith only [hp.1,hp.2,h₁])]
  have vₕ : p*(1-p) ≤ h*(1-h) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1-h-p by linarith only [hp.2,h₁])]
  have left : a^2*h*(1-h) ≤ 1 := by
    simpa [a,h] using (Rat.cast_le (K:=ℝ)).2 valid.1
  have right : 1 ≤ b^2*l*(1-l) := by
    simpa [b,l] using (Rat.cast_le (K:=ℝ)).2 valid.2
  let s := Real.sqrt (p*(1-p))
  have v : 0 < p*(1-p) := mul_pos (by linarith only [l₀,hp.1]) (by linarith only [h₁,hp.2])
  have ss : s^2 = p*(1-p) := Real.sq_sqrt v.le
  have sp : 0 < s := Real.sqrt_pos.mpr v
  have aa : (a*s)^2 ≤ 1 := by
    rw [mul_pow,ss]
    linarith only [left,mul_le_mul_of_nonneg_left vₕ (sq_nonneg a)]
  have bb : 1 ≤ (b*s)^2 := by
    rw [mul_pow,ss]
    linarith only [right,mul_le_mul_of_nonneg_left vₗ (sq_nonneg b)]
  change (band B.sLo B.sHi 10000).mem (1/s)
  apply band_mem (by decide)
  change a ≤ 1/s ∧ 1/s ≤ b
  constructor
  · apply (le_div_iff₀ sp).2
    nlinarith only [aa,sq_nonneg (a*s-1)]
  · apply (div_le_iff₀ sp).2
    have bs : 0 ≤ b*s := by dsimp [b]; positivity
    by_contra! small
    nlinarith only [bb,mul_pos (sub_pos.mpr small) (show 0 < b*s+1 by linarith only [bs])]

private theorem lower_deficit {p : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (d : ℝ) :
    25/1000 ≤ binomialSecondOrderDeficit p d / stationaryDen p := by
  let t := p-398/1000
  have t0 : 0 ≤ t := sub_nonneg.mpr hp.1
  have t1 : t ≤ 38/1000 := by dsimp [t]; linarith only [hp.2]
  have disc : 48/10000 ≤ (-7+130*p-165*p^2+50*p^3-23*p^4)/4320 := by
    rw [show p = 398/1000+t by dsimp [t];ring]
    linarith only [t0,pow_le_pow_left₀ t0 t1 2,pow_nonneg t0 3,pow_le_pow_left₀ t0 t1 4]
  have D0 := binomialSecondOrderDeficit_ge_three_thousandths
    (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ d
  have D : (48/10000:ℝ)/(602/1000) ≤ binomialSecondOrderDeficit p d := by
    have price := mul_le_mul_of_nonneg_right (show 1-p ≤ 602/1000 by linarith only [hp.1])
      (show 0 ≤ binomialSecondOrderDeficit p d by linarith only [D0])
    linarith only [disc,one_sub_mul_binomialSecondOrderDeficit p d,price,
      sq_nonneg ((1-p)*d+(5-7*p+p^2)/12)]
  have v : 0 < p*(1-p) := mul_pos (by linarith only [hp.1]) (by linarith only [hp.2])
  have q : 0 < p^2+(1-p)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have den : stationaryDen p ≤ 251/800 := by
    have r : Real.sqrt (2*Real.pi) ≤ 251/100 := (Real.sqrt_le_left (by norm_num)).2
      (by linarith only [certConstPi_upper])
    have c : p*(1-p)*(p^2+(1-p)^2) ≤ 1/8 := by nlinarith only [sq_nonneg (p*(1-p)-1/4)]
    unfold stationaryDen
    linarith only [mul_le_mul r c (mul_nonneg v.le q.le) (by norm_num)]
  have dp : 0 < stationaryDen p := by
    unfold stationaryDen
    linarith only [mul_pos (Real.sqrt_pos.mpr (show 0<2*Real.pi by positivity)) (mul_pos v q)]
  apply (le_div_iff₀ dp).2
  linarith only [D,den]

private theorem lower_first_order (B : LowBox) {p : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000)) :
    (7/5:ℝ)*(B.costDistance:ℝ)^2 ≤ esseenConstant-binomialFirstOrderCoeff p := by
  have star : (41886/100000:ℝ) ≤ pstar ∧ pstar ≤ 41887/100000 := by
    unfold pstar; constructor <;> linarith only [certConstSqrt10_lower,certConstSqrt10_upper]
  have dist : (B.costDistance:ℝ) ≤ |p-pstar| := by
    unfold LowBox.costDistance
    push_cast
    exact max_le (abs_nonneg _) (max_le
      (by linarith only [cell.2,star.1,neg_le_abs (p-pstar)])
      (by linarith only [cell.1,star.2,le_abs_self (p-pstar)]))
  have nn : (0:ℝ) ≤ B.costDistance := by unfold LowBox.costDistance; push_cast; exact le_max_left _ _
  have sq := pow_le_pow_left₀ nn dist 2
  rw [sq_abs] at sq
  rw [esseenConstant_sub_binomialFirstOrderCoeff p]
  have q : 0 < p^2+(1-p)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have qu : p^2+(1-p)^2 ≤ 55/100 := by
    nlinarith only [hp.1,hp.2,mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have sqrtHi : Real.sqrt (2*Real.pi) ≤ 251/100 := (Real.sqrt_le_left (by norm_num)).2
    (by linarith only [certConstPi_upper])
  have coeff : (7/5)*(3*Real.sqrt (2*Real.pi)*(p^2+(1-p)^2)) ≤ 3+Real.sqrt 10 := by
    linarith only [mul_le_mul sqrtHi qu q.le (by norm_num),certConstSqrt10_lower]
  apply (le_div_iff₀ (mul_pos (by positivity) q)).2
  nlinarith only [mul_le_mul_of_nonneg_right coeff (sq_nonneg (B.costDistance:ℝ)),
    mul_le_mul_of_nonneg_left sq (show 0 ≤ 3+Real.sqrt 10 by positivity)]

private theorem cell_deficit_le (B : LowBox) {p d : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    (B.deficit:ℝ) ≤ binomialSecondOrderDeficit p d / stationaryDen p := by
  have substrip (a b : ℕ) (h : a ≤ B.pLo ∧ B.pHi ≤ b) :
      p ∈ Icc ((a:ℝ)/1000) ((b:ℝ)/1000) := by
    obtain ⟨lo,hi⟩ := h
    exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (by norm_num)).trans cell.1,
      cell.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num))⟩
  unfold LowBox.deficit
  split_ifs with inner wide
  · simpa using stationary_critical_deficit (substrip _ _ inner) hd
  · simpa using stationary_wide_deficit (substrip _ _ wide) d
  · simpa using lower_deficit hp d

/-- A single cell's rational margin and certified core integral imply the
full manuscript debit at the actual binomial atom. -/
private theorem cell_score_at (B : LowBox) (cap : ℕ) (capHi : cap ≤ 2000)
    {root weight : ℝ} (margin : ((2/5)*((cap:ℝ)/100)+2/25)/root+1/500 < (B.deficit:ℝ)+weight*(B.costDistance:ℝ)^2) {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000))
    (hn : 421 ≤ n) (pos : 0 < root) (square : root^2 ≤ n) (coef : weight ≤ 7/5*(n:ℝ)) (top : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (core : binomialCoreAt p n k (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  have ng : (421:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith only [ng]
  have hc : (cap:ℝ)/100 ≤ 20 := by linarith only [show (cap:ℝ)≤2000 by exact_mod_cast capHi]
  have score := stationary_score_sub_secondOrder_le_from_421 (p:=p)
    ⟨hp.1, by linarith only [hp.2]⟩ hn top hd (by positivity) hc core
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have hk : k ≤ n := Nat.cast_le.mp (by nlinarith only [hd.2,hp.2,ng] : (k:ℝ) ≤ n)
  rw [positiveCdfScore_bernoulli_atom p ip n (by omega) k hk] at score
  apply stationary_price np pos (Real.le_sqrt_of_sq_le square)
    (D:=binomialSecondOrderDeficit p ((k:ℝ)-(n:ℝ)*p)/stationaryDen p) score
    (a:=weight*(B.costDistance:ℝ)^2) (b:=(B.deficit:ℝ))
  · have bound : weight*(B.costDistance:ℝ)^2/(n:ℝ) ≤ 7/5*(B.costDistance:ℝ)^2 := by
      rw [div_le_iff₀ np]
      linarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg (B.costDistance:ℝ))]
    linarith only [bound,lower_first_order B hp cell]
  · exact cell_deficit_le B hp cell hd
  · positivity
  · rwa [add_comm (weight*_)]

/-- Specialization to the margin used on the band starting at 700. -/
theorem lower_cell_score_lt (B : LowBox) (cap : ℕ) (capHi : cap ≤ 2000)
    (margin : B.Margin cap) {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000))
    (hn : 700 ≤ n) (top : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (core : binomialCoreAt p n k (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  have range : (700:ℝ) ≤ n := by exact_mod_cast hn
  apply cell_score_at B cap capHi (root:=529/20) (weight:=980) _ hp cell (by omega)
    (by norm_num) (by linarith only [range]) (by linarith only [range]) top hd core
  simpa [LowBox.Margin] using (Rat.cast_lt (K:=ℝ)).2 margin

/-- The 625-cell margin pays the same debit at the actual atom. -/
theorem cell_score_lt_625 (B : LowBox) (cap : ℕ) (capHi : cap ≤ 2000)
    (margin : B.Margin625 cap) {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000))
    (hn : 625 ≤ n) (top : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (core : binomialCoreAt p n k (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  have range : (625:ℝ) ≤ n := by exact_mod_cast hn
  apply cell_score_at B cap capHi (root:=25) (weight:=875) _ hp cell (by omega)
    (by norm_num) (by linarith only [range]) (by linarith only [range]) top hd core
  simpa [LowBox.Margin625] using (Rat.cast_lt (K:=ℝ)).2 margin

/-- A box on either short time band pays the manuscript debit. -/
theorem cell_score_lt_short (w : ShortBand) (B : LowBox) (cap : ℕ) (capHi : cap ≤ 2000)
    (margin : B.ShortMargin w cap) {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (cell : p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000))
    (hn : n ∈ w.samples)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (core : binomialCoreAt p n k (73/8) ≤ ((cap:ℝ)/100)/(n:ℝ)^2) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  obtain ⟨low,top,pos,square,coef⟩ := w.sample_bounds hn
  apply cell_score_at B cap capHi (root:=(w.root:ℝ)) (weight:=(w.weight:ℝ)) _ hp cell low
    pos square coef (by omega) hd core
  simpa [LowBox.ShortMargin] using (Rat.cast_lt (K:=ℝ)).2 margin

end BerryEsseen.StationaryPanels

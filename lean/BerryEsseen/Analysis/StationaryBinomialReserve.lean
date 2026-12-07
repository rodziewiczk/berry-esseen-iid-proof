module

public import BerryEsseen.Analysis.StationaryBinomialRemainder
public import BerryEsseen.Analysis.CriticalStationaryBinomial
public import BerryEsseen.Analysis.OffCriticalStationaryBinomial
public import BerryEsseen.Probability.CentralBinomialReserve
import all BerryEsseen.Analysis.BinomialSecondOrder
import all BerryEsseen.Analysis.CriticalStationaryBinomial
import all BerryEsseen.Analysis.OffCriticalStationaryBinomial

/-! # A quantitative reserve on the stationary count window

In the three central rows the quadratic second-order deficit pays the larger
remainder at the lower sample size. In the adjacent rows the first-order
coefficient already loses a fixed amount. The bound holds for every count
in the closed phase interval, including counts selected by stationarity.
-/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen

private def stationaryDen (p : ℝ) :=
  Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)

-- Writing v = p(1-p) gives v(p²+(1-p)²) = 1/8 - 2(v-1/4)².
private theorem stationaryDen_upper {p : ℝ} (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) :
    stationaryDen p ≤ 251/800 := by
  have hr : Real.sqrt (2*Real.pi) ≤ 251/100 := (Real.sqrt_le_left (by norm_num)).2
    (by linarith only [certConstPi_upper])
  have hv : p*(1-p)*(p^2+(1-p)^2) ≤ 1/8 := by
    nlinarith only [sq_nonneg (p*(1-p)-1/4)]
  have pos : 0 ≤ p*(1-p)*(p^2+(1-p)^2) := by
    positivity [show 0 ≤ p by linarith only [hp.1],show 0 ≤ 1-p by linarith only [hp.2]]
  unfold stationaryDen
  linarith only [mul_le_mul hr hv pos (by norm_num)]

private theorem stationary_critical_deficit {p d : ℝ} (hp : p ∈ Icc (416/1000:ℝ) (422/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    27/1000 ≤ binomialSecondOrderDeficit p d / stationaryDen p := by
  have floor := critical_deficit hp hd (by norm_num) (by norm_num)
  have D : (4950/1000000:ℝ)/(584/1000) ≤ binomialSecondOrderDeficit p d := by
    unfold deficitFloor at floor
    linarith only [floor,sq_nonneg (dist (581/1000*(-445/1000:ℝ)+179/1000) (581/1000*(-238/1000:ℝ)+195/1000))]
  have denom := stationaryDen_upper (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have dp : 0 < stationaryDen p := by
    unfold stationaryDen; positivity [show 0 < p by linarith only [hp.1],show 0 < 1-p by linarith only [hp.2]]
  rw [le_div_iff₀ dp]
  linarith only [D,denom]

-- The completed-square term is nonnegative for every phase. Keeping just
-- the discriminant already gives a useful reserve on the entire band.
private theorem stationary_wide_deficit {p : ℝ} (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (d : ℝ) :
    26/1000 ≤ binomialSecondOrderDeficit p d / stationaryDen p := by
  let t := p-408/1000
  have t0 : 0 ≤ t := sub_nonneg.mpr hp.1
  have t1 : t ≤ 22/1000 := by dsimp [t]; linarith only [hp.2]
  have disc : 49/10000 ≤ (-7+130*p-165*p^2+50*p^3-23*p^4)/4320 := by
    rw [show p = 408/1000+t by dsimp [t]; ring]
    linarith only [t0,pow_le_pow_left₀ t0 t1 2,pow_nonneg t0 3,pow_le_pow_left₀ t0 t1 4]
  have D0 := binomialSecondOrderDeficit_ge_three_thousandths
    (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ d
  have D : (49/10000:ℝ)/(592/1000) ≤ binomialSecondOrderDeficit p d := by
    have price := mul_le_mul_of_nonneg_right (show 1-p ≤ 592/1000 by linarith only [hp.1])
      (show 0 ≤ binomialSecondOrderDeficit p d by linarith only [D0])
    linarith only [disc,one_sub_mul_binomialSecondOrderDeficit p d,price,
      sq_nonneg ((1-p)*d+(5-7*p+p^2)/12)]
  have dp : 0 < stationaryDen p := by
    unfold stationaryDen; positivity [show 0 < p by linarith only [hp.1],show 0 < 1-p by linarith only [hp.2]]
  rw [le_div_iff₀ dp]
  linarith only [D,stationaryDen_upper hp]

private theorem stationary_price {F S D E a b t debit : ℝ} {n : ℕ} (hn : 0 < (n:ℝ))
    (ht : 0 < t) (root : t ≤ Real.sqrt n)
    (score : S-(F-D/(n:ℝ)) ≤ E/((n:ℝ)*Real.sqrt n))
    (first : F ≤ esseenConstant-a/(n:ℝ)) (second : b ≤ D) (hE : 0 ≤ E)
    (gap : E/t+debit < a+b) : S < esseenConstant-debit/n := by
  have err := div_le_div_of_nonneg_left hE ht root
  have price := div_le_div_of_nonneg_right err hn.le
  rw [div_div, mul_comm (Real.sqrt (n:ℝ))] at price
  have win := div_lt_div_of_pos_right gap hn
  rw [add_div (E/t) debit,add_div a b] at win
  linarith only [win,first,score,price,div_le_div_of_nonneg_right second hn.le]

private theorem stationary_atom_of_remainders {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 2500 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000))
    (E : Bool → ℝ) (t debit : ℝ) (ht : 0<t) (root : t^2 ≤ (n:ℝ))
    (innerPrice : 0 ≤ E true ∧ E true/t+debit < 27/1000)
    (outerPrice : 0 ≤ E false ∧ E false/t+debit < 1/34+26/1000)
    (bounds : ∀ inner : Bool, (inner = true → p ∈ Icc (416/1000:ℝ) (422/1000)) →
      binaryRightScore p n k - (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((k:ℝ)-(n:ℝ)*p) / stationaryDen p / (n:ℝ)) ≤
        E inner/((n:ℝ)*Real.sqrt n)) :
    binaryRightScore p n k < esseenConstant-debit/n := by
  have nr : (2500:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith only [nr]
  have hs := Real.le_sqrt_of_sq_le root
  by_cases middle : p ∈ Icc (416/1000:ℝ) (422/1000)
  · apply stationary_price np ht hs (bounds true (fun _ => middle)) (a:=0) (b:=27/1000)
    · simpa using binomialFirstOrderCoeff_le_esseenConstant p
    · exact stationary_critical_deficit middle hd
    · exact innerPrice.1
    · simpa only [zero_add] using innerPrice.2
  · have band : p ∈ Icc (199/500:ℝ) (109/250) := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    have off : p ≤ 416/1000 ∨ 422/1000 ≤ p := by by_contra! inside;exact middle ⟨inside.1.le,inside.2.le⟩
    apply stationary_price np ht hs (bounds false (by simp)) (a:=1/34) (b:=26/1000)
    · have e : (1/34:ℝ)/n ≤ 1/85000 := (div_le_iff₀ np).2 (by linarith only [nr])
      linarith only [e,off_three_row_reserve band off]
    · exact stationary_wide_deficit hp _
    · exact outerPrice.1
    · exact outerPrice.2

/-- A strict reserve at every count in the physical stationary rectangle,
uniform in both probability and phase through 100,000 summands. -/
theorem stationary_binomial_atom_reserve_10000_through_100000 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 10000 ≤ n) (htop : n ≤ 100000)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/400:ℝ)/n := by
  let cap (inner : Bool) : ℝ := if inner then 54/10 else 8
  have nr : (10000:ℝ) ≤ n := by exact_mod_cast hn
  apply stationary_atom_of_remainders hp (by omega) hd (fun inner => (2/5)*cap inner+1/4) 100 (1/400)
    (by norm_num) (by linarith only [nr]) (by norm_num [cap]) (by norm_num [cap])
  intro inner band
  have hc : 0 ≤ cap inner ∧ cap inner ≤ 20 := by cases inner <;> norm_num [cap]
  have core := StationaryPanels.core_bound inner hp band hn htop hd
  have score := stationary_score_sub_secondOrder_le hp hn hd hc.1 hc.2 core
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have hk : k ≤ n := Nat.cast_le.mp (by nlinarith only [hd.2,hp.2,nr] : (k:ℝ) ≤ n)
  rw [positiveCdfScore_bernoulli_atom p ip n (by omega) k hk] at score
  exact score

/-- A strict reserve at every count in the physical stationary rectangle,
uniform in both probability and phase from 4,900 through 10,000 summands. -/
theorem stationary_binomial_atom_reserve_4900_through_10000 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 4900 ≤ n) (htop : n ≤ 10000)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/250:ℝ)/n := by
  let cap (inner : Bool) : ℝ := if inner then 36/10 else 8
  have nr : (4900:ℝ) ≤ n := by exact_mod_cast hn
  apply stationary_atom_of_remainders hp (by omega) hd (fun inner => (2/5)*cap inner+3/25) 70 (1/250)
    (by norm_num) (by linarith only [nr]) (by norm_num [cap]) (by norm_num [cap])
  intro inner band
  have hc : 0 ≤ cap inner ∧ cap inner ≤ 20 := by cases inner <;> norm_num [cap]
  have core := StationaryPanels.core_bound_from_4900 inner hp band hn htop hd
  have score := stationary_score_sub_secondOrder_le_from_4900 hp hn hd hc.1 hc.2 core
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have hk : k ≤ n := Nat.cast_le.mp (by nlinarith only [hd.2,hp.2,nr] : (k:ℝ) ≤ n)
  rw [positiveCdfScore_bernoulli_atom p ip n (by omega) k hk] at score
  exact score

/-- The full manuscript debit at stationary counts, with no upper sample-size bound. -/
theorem stationary_binomial_atom_full_reserve_from_10000 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 10000 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases large : 100000 ≤ n
  · have pwide : p ∈ Icc (1/5:ℝ) (4/5) := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    exact central_binomial_atom_full_reserve_from_100000 pwide large
      (abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2]⟩)
  · exact (stationary_binomial_atom_reserve_10000_through_100000 hp hn (by omega) hd).trans_le
      (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) _)

/-- The full manuscript debit at stationary counts, with no upper sample-size bound. -/
theorem stationary_binomial_atom_full_reserve_from_4900 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 4900 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases large : 10000 ≤ n
  · exact stationary_binomial_atom_full_reserve_from_10000 hp large hd
  · exact (stationary_binomial_atom_reserve_4900_through_10000 hp hn (by omega) hd).trans_le
      (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) _)

/-- Between 2,500 and 4,900 the cutoff is fixed and the finite integral
estimate uses the sign of the next logarithm term. -/
theorem stationary_binomial_atom_reserve_2500_through_4900 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 2500 ≤ n) (htop : n ≤ 4900)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  let cap (inner : Bool) : ℝ := if inner then 28/10 else 59/10
  have nr : (2500:ℝ) ≤ n := by exact_mod_cast hn
  apply stationary_atom_of_remainders hp hn hd (fun inner => (2/5)*cap inner+3/25)
    50 (1/500) (by norm_num) (by linarith only [nr]) (by norm_num [cap]) (by norm_num [cap])
  intro inner hband
  have hc : 0 ≤ cap inner ∧ cap inner ≤ 20 := by cases inner <;> norm_num [cap]
  have integral := StationaryPanels.core_bound_from_2500 hp hn htop hd
  have upper :
      (if p ∈ Icc (416/1000:ℝ) (422/1000) then (28/10:ℝ) else 59/10) ≤ cap inner := by
    cases inner with
    | true => simp [cap,hband rfl]
    | false => split <;> norm_num [cap]
  have core := integral.trans (div_le_div_of_nonneg_right upper (sq_nonneg (n:ℝ)))
  have score := stationary_score_sub_secondOrder_le_from_2500 hp hn htop hd hc.1 hc.2 core
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have hk : k ≤ n := Nat.cast_le.mp (by
    nlinarith only [hd.2,hp.2,nr] : (k:ℝ) ≤ n)
  rw [positiveCdfScore_bernoulli_atom p ip n (by omega) k hk] at score
  exact score

/-- The manuscript-sized debit holds at every stationary count from 2,500
without an assumption on either predecessor. -/
theorem stationary_binomial_atom_full_reserve_from_2500 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 2500 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases large : 4900 ≤ n
  · exact stationary_binomial_atom_full_reserve_from_4900 hp large hd
  · exact stationary_binomial_atom_reserve_2500_through_4900 hp hn (by omega) hd

end BerryEsseen

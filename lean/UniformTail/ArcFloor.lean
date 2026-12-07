module

public import UniformTail.DecayFloor
public import integration.FourierWholeTail
import all integration.FourierArcPrice
import all integration.FourierWholeTail

/-! Each of the 24 subintervals uses one rational lower bound on
characteristic-function loss. The actual integral at n is bounded
with the decay factor stored at the floor N. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.HighFrequency
namespace Sharp.UniformTail

def arcRate (K l h : ℚ) : ℚ :=
  let x := max 0 (min (l*RationalRoot.lower K/2) (min (333/106-h*RationalRoot.upper K/2) (333/212)))
  let sine := x*(1-x^2/6+x^4/120-x^6/5040)
  let loss := 4*sine^2/K
  loss/2+loss^2/4

def arcChecks (N : ℕ) (M stop : ℚ) : Bool :=
  let b := LowFrequency.cutoff
  let edge (j : ℕ) := b+(stop-b)*j/24
  (List.range 24).all fun j => decayFloorCheck N (arcRate (M+3) (edge j) (edge (j+1)))

theorem arc_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {K l h : ℚ}
    (four : fourthMoment P+3 ≤ (K:ℝ)) (hl : 0 < l) (lh : l ≤ h)
    (gate : h*RationalRoot.upper K < 2*(333/106)) (safe : decayFloorCheck N (arcRate K l h)) :
    Real.sqrt (n:ℝ)*(∫ u in Ioc (l:ℝ) (h:ℝ), ‖marginalCharFun P u‖^n/u^3) ≤
      (arcPriceAt N K (RationalRoot.lower K) (RationalRoot.upper K) l h:ℝ) := by
  let x := max 0 (min (l*RationalRoot.lower K/2) (min (333/106-h*RationalRoot.upper K/2) (333/212)))
  let p := x*(1-x^2/6+x^4/120-x^6/5040)
  let y := 4*p^2/K
  let r := y/2+y^2/4
  have decay : Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*(r:ℝ))) ≤ (decayAt N r:ℝ) := decay_at_floor hN hn safe
  have K₀ : 0 < K := by
    have : (0:ℝ) < K := by linarith only [four,law.one_le_fourthMoment h4]
    exact_mod_cast this
  obtain ⟨root₀,rootSq,_,_⟩ := RationalRoot.brackets K₀.le
  have x₀ : 0 ≤ x := le_max_left ..
  have xmin : x=min (l*RationalRoot.lower K/2) (min (333/106-h*RationalRoot.upper K/2) (333/212)) :=
    max_eq_right (le_min (by positivity) (le_min (by linarith only [gate]) (by norm_num)))
  have x₁ : x ≤ l*RationalRoot.lower K/2 := xmin ▸ min_le_left ..
  have x₂ : x ≤ 333/106-h*RationalRoot.upper K/2 := xmin ▸ (min_le_right ..).trans (min_le_left ..)
  have cap : x ≤ 333/212 := xmin ▸ (min_le_right ..).trans (min_le_right ..)
  have p₀ : 0 ≤ p := by
    have small : x^2 ≤ (333/212:ℚ)^2 := pow_le_pow_left₀ x₀ cap 2
    have extra := mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 42-x^2 by linarith only [small])
    exact mul_nonneg x₀ (by nlinarith only [small,extra])
  have y₀ : 0 ≤ y := div_nonneg (by positivity) K₀.le
  have lr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hr : (l:ℝ) ≤ (h:ℝ) := by exact_mod_cast lh
  have sq := Real.sqrt_nonneg (K:ℝ)
  have lower : (RationalRoot.lower K:ℝ) ≤ Real.sqrt (K:ℝ) :=
    (Real.le_sqrt (by exact_mod_cast root₀) (by exact_mod_cast K₀.le)).mpr (by exact_mod_cast rootSq)
  have bound (u : ℝ) (hu : u ∈ Ioc (l:ℝ) (h:ℝ)) :
      ‖marginalCharFun P u‖^n ≤ Real.exp (-((n:ℝ)*(r:ℝ))) := by
    have u₀ := lr.trans hu.1
    have low := mul_le_mul hu.1.le lower (by exact_mod_cast root₀) u₀.le
    have high := mul_le_mul hu.2 (sqrt_upper K₀.le) sq (lr.le.trans hr)
    have loAngle := (Rat.cast_le (K:=ℝ)).mpr x₁
    have hiAngle := (Rat.cast_le (K:=ℝ)).mpr x₂
    have gg := (Rat.cast_lt (K:=ℝ)).mpr gate
    push_cast at loAngle hiAngle gg
    have folded := HighFrequency.folded_sine (x:=(x:ℝ)) (t:=u*Real.sqrt (K:ℝ)/2) (by exact_mod_cast x₀)
      (by linarith only [low,loAngle]) (by linarith only [high,hiAngle,Real.pi_gt_d20])
    have price : (p:ℝ) ≤ Real.sin (u*Real.sqrt (K:ℝ)/2) := by simpa [p] using folded
    have lost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast p₀) price 2)
      (show 0 ≤ 4/(K:ℝ) by exact div_nonneg (by norm_num) (by exact_mod_cast K₀.le))
    have modulus := first_arc_modulus law h4 four u₀.le (by linarith only [high,gg,Real.pi_gt_d20])
    have localBound : ‖marginalCharFun P u‖^2 ≤ 1-(y:ℝ) := by
      dsimp only [y]; push_cast
      rw [show 4*(p:ℝ)^2/(K:ℝ)=4/(K:ℝ)*(p:ℝ)^2 by ring]
      exact modulus.trans (sub_le_sub_left lost 1)
    simpa [r] using HighFrequency.power_price n (norm_nonneg _) (by exact_mod_cast y₀) localBound
  let e := Real.exp (-((n:ℝ)*(r:ℝ)))
  have integral := setIntegral_mono_on
    ((integrableOn_norm_marginalCharFun_pow_div_cube P n lr).mono_set Ioc_subset_Ioi_self)
    (((integrableOn_inv_cube_Ioi lr).mono_set (show Ioc (l:ℝ) (h:ℝ) ⊆ Ioi (l:ℝ) from Ioc_subset_Ioi_self)).const_mul e)
    measurableSet_Ioc (fun u hu => show ‖marginalCharFun P u‖^n/u^3 ≤ e*(1/u^3) by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (bound u hu) (pow_pos (lr.trans hu.1) 3).le)
  rw [integral_const_mul,integral_Ioc_inv_cube_eq_zpow lr hr] at integral
  simp only [zpow_neg,zpow_ofNat,←one_div] at integral
  have ww : 0 ≤ (1/(l:ℝ)^2-1/(h:ℝ)^2)/2 :=
    div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos lr)
      (pow_le_pow_left₀ lr.le hr 2))) (by norm_num)
  apply (mul_le_mul_of_nonneg_left integral (Real.sqrt_nonneg (n:ℝ))).trans
  rw [←mul_assoc]
  have scaled := mul_le_mul_of_nonneg_right decay ww
  change _ ≤ ((decayAt N r*(1/l^2-1/h^2)/2:ℚ):ℝ)
  push_cast; apply scaled.trans_eq; ring

theorem first_arc_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M stop A : ℚ}
    (four : fourthMoment P ≤ (M:ℝ)) (hs : LowFrequency.cutoff ≤ stop)
    (accepted : firstArcAt N M stop = some A) (safe : arcChecks N M stop) :
    scaledMarginalTailAt n P LowFrequency.cutoff ≤ (A:ℝ)+scaledMarginalTailAt n P stop := by
  let b := LowFrequency.cutoff
  let K := M+3
  let edge (j : ℕ) := b+(stop-b)*j/24
  let price (j : ℕ) := arcPriceAt N K (RationalRoot.lower K) (RationalRoot.upper K) (edge j) (edge (j+1))
  have b₀ : 0 < b := by norm_num [b,LowFrequency.cutoff]
  have K₀ : 0 ≤ K := by
    have cmp := (law.one_le_fourthMoment h4).trans four
    have m₀ : (1:ℚ) ≤ M := by exact_mod_cast cmp
    dsimp [K]; linarith
  have root₀ := (RationalRoot.brackets K₀).2.2.1.le
  have step₀ : 0 ≤ stop-b := sub_nonneg.mpr hs
  have order (j i : ℕ) (ji : j ≤ i) : edge j ≤ edge i := by
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ji : (j:ℚ) ≤ i) step₀
    dsimp only [edge]; linarith only [h]
  have zero : edge 0=b := by simp [edge]
  have last : edge 24=stop := by dsimp [edge]; norm_num
  have fourK : fourthMoment P+3 ≤ (K:ℝ) := by dsimp [K]; push_cast; linarith only [four]
  change (if stop*RationalRoot.upper K < 2*(333/106) then
    some (up (∑ j ∈ Finset.range 24, price j) (10^9)) else none) = some A at accepted
  split at accepted
  · rename_i gate
    change stop*RationalRoot.upper K < 2*(333/106) at gate
    have summed (i : ℕ) (hi : i ≤ 24) : scaledMarginalTailAt n P b ≤
        ((∑ j ∈ Finset.range i, price j : ℚ):ℝ) + scaledMarginalTailAt n P (edge i) := by
      induction i with
      | zero => simp [zero]
      | succ i ih =>
        have before := ih (by omega)
        have el : 0 < edge i := b₀.trans_le (zero ▸ order 0 i (Nat.zero_le i))
        have eh := order i (i+1) (Nat.le_succ i)
        have cap := (order (i+1) 24 hi).trans_eq last
        have guard := List.all_eq_true.mp safe i (List.mem_range.mpr (by omega))
        have pg := arc_at_floor hN hn law h4 fourK el eh ((mul_le_mul_of_nonneg_right cap root₀).trans_lt gate) guard
        rw [HighFrequency.split_scaled n P el eh] at before
        rw [Finset.sum_range_succ,Rat.cast_add]
        change _ ≤ (price i:ℝ) at pg
        linarith only [before,pg]
    have full := summed 24 le_rfl
    rw [last] at full
    have eq : up (∑ j ∈ Finset.range 24, price j) (10^9) = A := Option.some.inj accepted
    have rounded : ((∑ j ∈ Finset.range 24, price j : ℚ):ℝ) ≤ (A:ℝ) := by
      exact_mod_cast (le_up _ (by decide : 0 < 10^9)).trans_eq eq
    exact full.trans (add_le_add rounded le_rfl)
  · contradiction

end Sharp.UniformTail
#print axioms Sharp.UniformTail.first_arc_at_floor

module

public import integration.FourierArcPrice
public import integration.FourierPeriodsFrom

/-! Combine the genuine pair-event estimate with any accepted first-arc
split. The 24 intervals telescope in the original marginal integral;
the Gaussian reference is charged only once, at the original cutoff. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

private theorem split_scaled (n : ℕ) (P : ProbabilityMeasure ℝ) {l h : ℚ} (hl : 0 < l) (lh : l ≤ h) :
    scaledMarginalTailAt n P l = Real.sqrt (n:ℝ)*(∫ u in Ioc (l:ℝ) (h:ℝ), ‖marginalCharFun P u‖^n/u^3)
      + scaledMarginalTailAt n P h := by
  have hr : (l:ℝ) ≤ (h:ℝ) := by exact_mod_cast lh
  have it := integrableOn_norm_marginalCharFun_pow_div_cube P n (by exact_mod_cast hl : 0 < (l:ℝ))
  unfold scaledMarginalTailAt
  rw [←Ioc_union_Ioi_eq_Ioi hr,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (it.mono_set Ioc_subset_Ioi_self) (it.mono_set (Ioi_subset_Ioi hr)),mul_add]

theorem first_arc_price {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M stop A : ℚ}
    (four : fourthMoment P ≤ (M:ℝ)) (hs : LowFrequency.cutoff ≤ stop)
    (accepted : firstArcAt n M stop = some A) :
    scaledMarginalTailAt n P LowFrequency.cutoff ≤ (A:ℝ)+scaledMarginalTailAt n P stop := by
  let b := LowFrequency.cutoff
  let K := M+3
  let edge (j : ℕ) := b+(stop-b)*j/24
  let price (j : ℕ) := arcPriceAt n K (RationalRoot.lower K) (RationalRoot.upper K) (edge j) (edge (j+1))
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
        have pg := arc_price hn law h4 fourK el eh ((mul_le_mul_of_nonneg_right cap root₀).trans_lt gate)
        rw [split_scaled n P el eh] at before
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

theorem PairBounds.whole_price_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {E : Set (ℝ × ℝ)} {α S d M : ℚ}
    (ev : PairBounds P E α S d) (four : fourthMoment P ≤ (M:ℝ)) :
    Real.sqrt (n:ℝ)*LowFrequency.highIntegralAt n P ≤ (wholePeriodsAt n α S d M:ℝ) := by
  let b := LowFrequency.cutoff
  have b₀ : 0 < b := by norm_num [b,LowFrequency.cutoff]
  let stops : List ℚ := [3/2,2,5/2]
  let refineAt := refinePeriodPriceAt n α S d M
  have rounded : fourthMoment P ≤ (up M 16:ℝ) := four.trans (by exact_mod_cast le_up M (by decide : 0 < 16))
  have valid (s : List ℚ) (ok : ∀ t ∈ s, b ≤ t) (v : ℚ)
      (hv : scaledMarginalTailAt n P b ≤ (v:ℝ)) :
      scaledMarginalTailAt n P b ≤ ((s.foldl refineAt v:ℚ):ℝ) := by
    induction s generalizing v with
    | nil => exact hv
    | cons t ts ih =>
      apply ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      have bt := ok t (by simp)
      unfold refineAt refinePeriodPriceAt
      split
      · exact hv
      · rename_i A ha
        have start := first_arc_price hn law h4 rounded bt ha
        have rest := ev.from_cutoff hn law (b₀.trans_le bt)
        have upRest : scaledMarginalTailAt n P t ≤ (up (periodsFromAt n α S d t) (10^9):ℝ) :=
          rest.trans (by exact_mod_cast le_up _ (by decide : 0 < 10^9))
        push_cast
        exact le_min hv (start.trans (add_le_add_right upRest _))
  have best := valid stops (by norm_num [b,LowFrequency.cutoff,stops])
    _ (ev.from_cutoff hn law b₀)
  let price := stops.foldl refineAt (periodsFromAt n α S d b)
  have marginal : scaledMarginalTailAt n P b ≤ (up price (10^9):ℝ) :=
    best.trans (by exact_mod_cast le_up price (by decide : 0 < 10^9))
  have sum := mul_le_mul_of_nonneg_left (high_le_sum hn P) (Real.sqrt_nonneg (n:ℝ))
  rw [mul_add] at sum
  apply sum.trans
  change _ ≤ ((up price (10^9)+gaussianAt n M:ℚ):ℝ)
  rw [Rat.cast_add]
  exact add_le_add marginal (gaussian_price hn law h4 four)

theorem PairBounds.whole_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {E : Set (ℝ × ℝ)} {α S d M : ℚ}
    (ev : PairBounds P E α S d) (four : fourthMoment P ≤ (M:ℝ)) :
    Real.sqrt 15*LowFrequency.highIntegral P ≤ (wholePeriods α S d M:ℝ) :=
  ev.whole_price_at (n:=15) (by decide) law h4 four

end Sharp.HighFrequency

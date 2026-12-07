module

public import BerryEsseen.Certificates.Data.SupportCol3N20To24Checks
public import BerryEsseen.Certificates.Data.SupportCol3N15To19Checks
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Checks
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Checks
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks
public import BerryEsseen.Certificates.Data.SupportTailN4Checks
public import BerryEsseen.Certificates.Data.SupportTailN5To9AChecks
public import BerryEsseen.Certificates.Data.SupportTailN5To9BChecks
public import BerryEsseen.Certificates.Data.SupportTailN5To9CChecks
public import BerryEsseen.Certificates.Data.SupportTailN5To9DChecks
public import BerryEsseen.Certificates.Data.SupportTailN5To9EChecks
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks
public import BerryEsseen.Certificates.Data.SupportTailN10To14BChecks
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks
public import BerryEsseen.Certificates.Data.SupportTailN20To24Checks
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks
public import BerryEsseen.Certificates.Data.SupportTailN32To39Checks
public import BerryEsseen.Probability.SupportRows
public import BerryEsseen.Probability.SupportRowsExtra
public import BerryEsseen.Probability.FiniteFourierRegions
public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Probability.FourSummandLocalization

/-!
# Bounded-Support Two-Corner Prawitz Regional Exclusions and Shevtsova-Free Optimizer Localization

Completes the bounded-support Fourier complements of Table `j:finite:region-table`
(`sections/finite.tex`, lines 3093–3150) together with Shevtsova-free large-`ρ` upper-tail
elimination across every finite index `4 ≤ n ≤ 39`:

1. **Support-restricted regional Fourier bounds (`normalizedScore P n < 4097 / 10000`):**
   - `20 ≤ n ≤ 24` on `ρ ∈ [9 / 8, 6 / 5]` under `∀ᵐ x ∂P, |x| ≤ 3`;
   - `15 ≤ n ≤ 19` on `ρ ∈ [23 / 20, 33 / 25]` under `∀ᵐ x ∂P, |x| ≤ 3`;
   - `10 ≤ n ≤ 14` on `ρ ∈ [23 / 20, 71 / 50]` under `∀ᵐ x ∂P, |x| ≤ 3`;
   - `6 ≤ n ≤ 9` on `ρ ∈ [237 / 200, 7361 / 4000]` under the 6-row `SupportRows` step table;
   - `n = 5` on `ρ ∈ [6 / 5, 7361 / 4000]` under the 6-row `SupportRows` step table.

2. **Complete Shevtsova-free `n = 4` optimizer localization (`n4_optimizer_localization_unrestricted`):**
   Combines `SupportTailN4` (`ρ ∈ [979013 / 533000, 27 / 10]` at target `256 / 625 = 0.4096`)
   with the closed-CDF Cantelli bound (`ρ > 1355 / 512`) to prove
   `thirdAbsoluteMoment P < 979013 / 533000 < 46 / 25` and discharge the third-moment cap in
   `n4_optimizer_localization` (`j:finite:n4-localization`).

3. **Complete Shevtsova-free optimizer `ρ`-localization into Column 2 (`5 ≤ n ≤ 39`):**
   Combines the bounded-support Column-3 covers, the unrestricted Fourier covers of
   `FiniteFourierRegions`, the bounded-support upper-tail covers, and `CantelliBound` to confine
   every hypothetical positive ratio maximizer `(P, H)` (with arbitrary zero atom `P {0} ≥ 0`)
   under `optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` to the exact count regions:
   - `n = 5`: `thirdAbsoluteMoment P < 6 / 5` and `∀ y ∈ supp P, |y| < 99 / 40`;
   - `6 ≤ n ≤ 9`: `thirdAbsoluteMoment P < 237 / 200` and `∀ y ∈ supp P, |y| < 5 / 2`;
   - `10 ≤ n ≤ 14`: `thirdAbsoluteMoment P < 23 / 20` and `∀ y ∈ supp P, |y| < 12 / 5`;
   - `15 ≤ n ≤ 19`: `thirdAbsoluteMoment P < 23 / 20` and `∀ y ∈ supp P, |y| < 3`;
   - `20 ≤ n ≤ 24`: `thirdAbsoluteMoment P < 9 / 8` and `∀ y ∈ supp P, |y| < 3`;
   - `25 ≤ n ≤ 39`: `thirdAbsoluteMoment P < 6 / 5`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Step-Table, Linear-Tail, Attainment, and Cantelli Bridge Helpers -/

private theorem forall_of_allBoolList {α : Type} {p : α → Bool} {xs : List α}
    (h : allBoolList p xs = true) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro _ hx; nomatch hx
  | cons a rest ih =>
    unfold allBoolList at h
    rw [Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 x hmem

/-- Pure `Bool` membership check in a piecewise `(rhoCap, R₀)` support-contraction table. -/
def anyStepRow : List (URat × URat) → URat → URat → Bool
  | [], _, _ => false
  | (rCap, rRad) :: rest, rHi, R =>
    (rCap.valid && rRad.valid && URat.leVal rHi rCap && URat.leVal rRad R) ||
      anyStepRow rest rHi R

/-- Strip-level step-radius checker against a piecewise `(rhoCap, R₀)` support table. -/
def checkStepRadiusTable (rows : List (URat × URat)) (s : SupportStripSpec) : Bool :=
  s.rhoHi.valid && s.R.valid && anyStepRow rows s.rhoHi s.R

private theorem exists_of_anyStepRow {rows : List (URat × URat)} {rHi R : URat}
    (h : anyStepRow rows rHi R = true) :
    ∃ p ∈ rows, p.1.valid = true ∧ p.2.valid = true ∧
      URat.leVal rHi p.1 = true ∧ URat.leVal p.2 R = true := by
  induction rows with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨rCap, rRad⟩
    unfold anyStepRow at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · simp only [Bool.and_eq_true, and_assoc] at hhead
      exact ⟨(rCap, rRad), List.Mem.head _, hhead.1, hhead.2.1, hhead.2.2.1, hhead.2.2.2⟩
    · obtain ⟨p, hp, h1, h2, h3, h4⟩ := ih htail
      exact ⟨p, List.Mem.tail _ hp, h1, h2, h3, h4⟩

/-- Piecewise-support specialization of `StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec_stepR
    {cover : SupportCoverSpec} {rows : List (URat × URat)}
    (hvalid : checkSupportCoverSpec cover = true)
    (htab : allBoolList (checkStepRadiusTable rows) cover.strips = true)
    {n : ℕ} (hn : n ∈ cover.ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal)
    (hrows : ∀ p ∈ rows,
      thirdAbsoluteMoment P ≤ p.1.toReal → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ p.2.toReal) :
    normalizedScore P n < cover.target.toReal := by
  refine hP.normalizedScore_lt_of_checkSupportCoverSpec hvalid hn hρ ?_
  intro strip hstrip_mem hρ_strip
  have hst := forall_of_allBoolList htab strip hstrip_mem
  unfold checkStepRadiusTable at hst
  simp only [Bool.and_eq_true, and_assoc] at hst
  rcases hst with ⟨hrHi_val, hR_val, hany⟩
  obtain ⟨p, hp_mem, hp1_val, hp2_val, hle_rho, hle_R⟩ := exists_of_anyStepRow hany
  have hρ_le_p : thirdAbsoluteMoment P ≤ p.1.toReal :=
    hρ_strip.2.trans (URat.toReal_le_of_leVal hrHi_val hp1_val hle_rho)
  have hp_le_R : p.2.toReal ≤ strip.R.toReal :=
    URat.toReal_le_of_leVal hp2_val hR_val hle_R
  filter_upwards [hrows p hp_mem hρ_le_p] with x hx
  exact hx.trans hp_le_R

/-- Pure `Bool` strip check for the universal linear tail envelope `2 * s.rhoHi + 5 / 2 ≤ s.R`. -/
def checkLinearTailRadius (s : SupportStripSpec) : Bool :=
  s.rhoHi.valid && s.R.valid &&
    Nat.ble
      (Nat.mul s.R.den (Nat.add (Nat.mul 4 s.rhoHi.num) (Nat.mul 5 s.rhoHi.den)))
      (Nat.mul (Nat.mul 2 s.rhoHi.den) s.R.num)

/-- Linear-tail specialization of `StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec`
instantiated via `ae_abs_le_two_mul_add_five_halves_of_attains` (`4 ≤ n`). -/
theorem normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
    {cover : SupportCoverSpec}
    (hvalid : checkSupportCoverSpec cover = true)
    (hlin : allBoolList checkLinearTailRadius cover.strips = true)
    {n : ℕ} (hn : n ∈ cover.ns) (hn4 : 4 ≤ n)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H A : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hCA : A ≤ optimalConstant n)
    (hC : (256 / 625 : ℝ) ≤ optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal) :
    normalizedScore P n < cover.target.toReal := by
  refine hP.normalizedScore_lt_of_checkSupportCoverSpec hvalid hn hρ ?_
  intro strip hstrip_mem hρ_strip
  have hst := forall_of_allBoolList hlin strip hstrip_mem
  unfold checkLinearTailRadius at hst
  simp only [Bool.and_eq_true, and_assoc] at hst
  rcases hst with ⟨hrHi_val, hR_val, hble⟩
  have hnat := Nat.le_of_ble_eq_true hble
  have hreal :
      (strip.R.den : ℝ) * (4 * (strip.rhoHi.num : ℝ) + 5 * (strip.rhoHi.den : ℝ)) ≤
        (2 * (strip.rhoHi.den : ℝ)) * (strip.R.num : ℝ) := by exact_mod_cast hnat
  have hd_r : 0 < (strip.rhoHi.den : ℝ) := strip.rhoHi.den_pos_of_valid hrHi_val
  have hd_R : 0 < (strip.R.den : ℝ) := strip.R.den_pos_of_valid hR_val
  have hlin_le : 2 * strip.rhoHi.toReal + 5 / 2 ≤ strip.R.toReal := by
    unfold URat.toReal
    have hden_pos : 0 < (2 * (strip.rhoHi.den : ℝ)) * (strip.R.den : ℝ) := by positivity
    have hrew :
        (strip.R.num : ℝ) / (strip.R.den : ℝ) -
            (2 * ((strip.rhoHi.num : ℝ) / (strip.rhoHi.den : ℝ)) + 5 / 2) =
          ((2 * (strip.rhoHi.den : ℝ)) * (strip.R.num : ℝ) -
            (strip.R.den : ℝ) * (4 * (strip.rhoHi.num : ℝ) + 5 * (strip.rhoHi.den : ℝ))) /
            ((2 * (strip.rhoHi.den : ℝ)) * (strip.R.den : ℝ)) := by
      field_simp [hd_r.ne', hd_R.ne']
      ring
    exact sub_nonneg.mp (hrew ▸ div_nonneg (by linarith) hden_pos.le)
  have hae := ae_abs_le_two_mul_add_five_halves_of_attains hP hn4 hA hCA hC hmax hρ_strip.2
  filter_upwards [hae] with x hx
  exact hx.trans hlin_le

private theorem ae_abs_le_of_support_lt {P : ProbabilityMeasure ℝ} {R : ℝ}
    (h : ∀ y ∈ (P : Measure ℝ).support, |y| < R) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  filter_upwards [hae_supp] with x hx
  exact (h x hx).le

/-- Any attained positive closed-CDF raw-sum ratio at `0 < n` implies
`optimalConstant n ≤ normalizedScore P n` (retaining atoms). -/
theorem optimalConstant_le_normalizedScore_of_rawRatio
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    optimalConstant n ≤ normalizedScore P n := by
  have hpos : BerryEsseen.Mixture.positiveCdfScore P n (H / Real.sqrt (n : ℝ)) = optimalConstant n := by
    unfold BerryEsseen.Mixture.positiveCdfScore
    rw [closedCDF_normalizedSumLaw_raw P n hn H]
    exact hmax
  rw [← hpos]
  exact positiveCdfScore_le_normalizedScore P hP n (H / Real.sqrt (n : ℝ))

private theorem cantelli_threshold_lt_of_sq {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hsq : (5420 / 4097 : ℝ) ^ 2 * (n : ℝ) < c ^ 2) :
    (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < c := by
  have hsq_lhs : ((5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 =
      (5420 / 4097 : ℝ) ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum_pos : 0 < c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hprod :
      0 < (c - (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) *
            (c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) := by
    have hexp :
        (c - (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) *
            (c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) =
          c ^ 2 - ((5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by ring
    rw [hexp, hsq_lhs]
    linarith
  exact sub_pos.mp (pos_of_mul_pos_left hprod hsum_pos.le)

/-! ## 2. Bounded-Support Regional Fourier Exclusions (`j:finite:region-table` Column 3) -/

private theorem supCol3N20To24_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨3, 1⟩ s.R) supCol3N20To24Cover.strips = true := by
  prawitz_kernel_rfl

/-- Bounded-support Fourier regional exclusion across `n ∈ [20, 24]` on
`thirdAbsoluteMoment P ∈ [9/8, 6/5]` under `∀ᵐ x ∂P, |x| ≤ 3`
(Table `j:finite:region-table`, row `20--24`, arbitrary zero atom `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_fourier_cap_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (9 / 8 : ℝ) (6 / 5)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ supCol3N20To24Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hc : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supCol3N20To24Cover]
  have hlo : supCol3N20To24Cover.rhoStart.toReal = (9 / 8 : ℝ) := by
    change (URat.mk 9 8).toReal = (9 / 8 : ℝ); norm_num [URat.toReal]
  have hhi : supCol3N20To24Cover.rhoEnd.toReal = (6 / 5 : ℝ) := by
    change (URat.mk 6 5).toReal = (6 / 5 : ℝ); norm_num [URat.toReal]
  have htgt : supCol3N20To24Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hR3 : (⟨3, 1⟩ : URat).toReal = (3 : ℝ) := by norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supCol3N20To24Cover.rhoStart.toReal supCol3N20To24Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by rwa [hR3]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    supCol3N20To24Cover_ok supCol3N20To24_constR (by decide) hn_mem hsupp' hρ'

/-- Bounded-support Esseen-constant exclusion across `n ∈ [20, 24]` on `ρ ∈ [9/8, 6/5]`
under `∀ᵐ x ∂P, |x| ≤ 3`. -/
theorem StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_esseenConstant_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (9 / 8 : ℝ) (6 / 5)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_to_twenty_four_lt_fourier_cap_of_abs_le_three hn hsupp hρ).trans
    certConstCE_lower

private theorem supCol3N15To19_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨3, 1⟩ s.R) supCol3N15To19Cover.strips = true := by
  prawitz_kernel_rfl

/-- Bounded-support Fourier regional exclusion across `n ∈ [15, 19]` on
`thirdAbsoluteMoment P ∈ [23/20, 33/25]` under `∀ᵐ x ∂P, |x| ≤ 3`
(Table `j:finite:region-table`, row `15--19`, arbitrary zero atom `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_fourier_cap_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (23 / 20 : ℝ) (33 / 25)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ supCol3N15To19Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hc : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supCol3N15To19Cover]
  have hlo : supCol3N15To19Cover.rhoStart.toReal = (23 / 20 : ℝ) := by
    change (URat.mk 23 20).toReal = (23 / 20 : ℝ); norm_num [URat.toReal]
  have hhi : supCol3N15To19Cover.rhoEnd.toReal = (33 / 25 : ℝ) := by
    change (URat.mk 33 25).toReal = (33 / 25 : ℝ); norm_num [URat.toReal]
  have htgt : supCol3N15To19Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hR3 : (⟨3, 1⟩ : URat).toReal = (3 : ℝ) := by norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supCol3N15To19Cover.rhoStart.toReal supCol3N15To19Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by rwa [hR3]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    supCol3N15To19Cover_ok supCol3N15To19_constR (by decide) hn_mem hsupp' hρ'

/-- Bounded-support Esseen-constant exclusion across `n ∈ [15, 19]` on `ρ ∈ [23/20, 33/25]`
under `∀ᵐ x ∂P, |x| ≤ 3`. -/
theorem StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_esseenConstant_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (23 / 20 : ℝ) (33 / 25)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap_of_abs_le_three hn hsupp hρ).trans
    certConstCE_lower

private theorem supCol3N10To14_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨3, 1⟩ s.R) supCol3N10To14Cover.strips = true := by
  prawitz_kernel_rfl

/-- Bounded-support Fourier regional exclusion across `n ∈ [10, 14]` on
`thirdAbsoluteMoment P ∈ [23/20, 71/50]` under `∀ᵐ x ∂P, |x| ≤ 3`
(Table `j:finite:region-table`, row `10--14`, arbitrary zero atom `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_ten_to_fourteen_lt_fourier_cap_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (23 / 20 : ℝ) (71 / 50)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ supCol3N10To14Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hc : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supCol3N10To14Cover]
  have hlo : supCol3N10To14Cover.rhoStart.toReal = (23 / 20 : ℝ) := by
    change (URat.mk 23 20).toReal = (23 / 20 : ℝ); norm_num [URat.toReal]
  have hhi : supCol3N10To14Cover.rhoEnd.toReal = (71 / 50 : ℝ) := by
    change (URat.mk 71 50).toReal = (71 / 50 : ℝ); norm_num [URat.toReal]
  have htgt : supCol3N10To14Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hR3 : (⟨3, 1⟩ : URat).toReal = (3 : ℝ) := by norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supCol3N10To14Cover.rhoStart.toReal supCol3N10To14Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by rwa [hR3]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    supCol3N10To14Cover_ok supCol3N10To14_constR (by decide) hn_mem hsupp' hρ'

/-- Bounded-support Esseen-constant exclusion across `n ∈ [10, 14]` on `ρ ∈ [23/20, 71/50]`
under `∀ᵐ x ∂P, |x| ≤ 3`. -/
theorem StandardizedLaw.normalizedScore_ten_to_fourteen_lt_esseenConstant_of_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (23 / 20 : ℝ) (71 / 50)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_ten_to_fourteen_lt_fourier_cap_of_abs_le_three hn hsupp hρ).trans
    certConstCE_lower

/-- The 6-row `(rhoCap, R₀)` support table for `6 ≤ n ≤ 9` on `[237/200, 7361/4000]`. -/
def supportCol3RowsN6To9 : List (URat × URat) :=
  [(⟨6, 5⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨3, 1⟩), (⟨3, 2⟩, ⟨16, 5⟩),
   (⟨8, 5⟩, ⟨17, 5⟩), (⟨17, 10⟩, ⟨18, 5⟩), (⟨7361, 4000⟩, ⟨19, 5⟩)]

private theorem supCol3N6To7_stepR :
    allBoolList (checkStepRadiusTable supportCol3RowsN6To9) supCol3N6To7Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9_stepR :
    allBoolList (checkStepRadiusTable supportCol3RowsN6To9) supCol3N8To9Cover.strips = true := by
  prawitz_kernel_rfl

/-- Bounded-support Fourier regional exclusion across `n ∈ [6, 9]` on
`thirdAbsoluteMoment P ∈ [237/200, 7361/4000]` under the 6-row step support envelope
(Table `j:finite:region-table`, row `6--9`, arbitrary zero atom `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_six_to_nine_lt_fourier_cap_of_step_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 6 9)
    (hrows : ∀ p ∈ supportCol3RowsN6To9,
      thirdAbsoluteMoment P ≤ p.1.toReal → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ p.2.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (237 / 200 : ℝ) (7361 / 4000)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  rcases hn with ⟨h1, h2⟩
  by_cases hn7 : n ≤ 7
  · have hn_mem : n ∈ supCol3N6To7Cover.ns := by
      have hc : n = 6 ∨ n = 7 := by omega
      rcases hc with rfl | rfl <;> simp [supCol3N6To7Cover]
    have hlo : supCol3N6To7Cover.rhoStart.toReal = (237 / 200 : ℝ) := by
      change (URat.mk 237 200).toReal = (237 / 200 : ℝ); norm_num [URat.toReal]
    have hhi : supCol3N6To7Cover.rhoEnd.toReal = (7361 / 4000 : ℝ) := by
      change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
    have htgt : supCol3N6To7Cover.target.toReal = (4097 / 10000 : ℝ) := by
      change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
    have hρ' : thirdAbsoluteMoment P ∈
        Set.Icc supCol3N6To7Cover.rhoStart.toReal supCol3N6To7Cover.rhoEnd.toReal := by
      rwa [hlo, hhi]
    rw [← htgt]
    exact hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
      supCol3N6To7Cover_ok supCol3N6To7_stepR hn_mem hρ' hrows
  · have hn_mem : n ∈ supCol3N8To9Cover.ns := by
      have hc : n = 8 ∨ n = 9 := by omega
      rcases hc with rfl | rfl <;> simp [supCol3N8To9Cover]
    have hlo : supCol3N8To9Cover.rhoStart.toReal = (237 / 200 : ℝ) := by
      change (URat.mk 237 200).toReal = (237 / 200 : ℝ); norm_num [URat.toReal]
    have hhi : supCol3N8To9Cover.rhoEnd.toReal = (7361 / 4000 : ℝ) := by
      change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
    have htgt : supCol3N8To9Cover.target.toReal = (4097 / 10000 : ℝ) := by
      change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
    have hρ' : thirdAbsoluteMoment P ∈
        Set.Icc supCol3N8To9Cover.rhoStart.toReal supCol3N8To9Cover.rhoEnd.toReal := by
      rwa [hlo, hhi]
    rw [← htgt]
    exact hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
      supCol3N8To9Cover_ok supCol3N8To9_stepR hn_mem hρ' hrows

/-- The 6-row `(rhoCap, R₀)` support table for `n = 5` on `[6/5, 7361/4000]`. -/
def supportCol3RowsN5 : List (URat × URat) :=
  [(⟨5, 4⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨117, 40⟩), (⟨3, 2⟩, ⟨25, 8⟩),
   (⟨8, 5⟩, ⟨133, 40⟩), (⟨17, 10⟩, ⟨7, 2⟩), (⟨7361, 4000⟩, ⟨15, 4⟩)]

private theorem supCol3N5_stepR :
    allBoolList (checkStepRadiusTable supportCol3RowsN5) supCol3N5Cover.strips = true := by
  prawitz_kernel_rfl

/-- Bounded-support Fourier regional exclusion at `n = 5` on
`thirdAbsoluteMoment P ∈ [6/5, 7361/4000]` under the 6-row step support envelope
(Table `j:finite:region-table`, row `5`, arbitrary zero atom `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_five_lt_fourier_cap_of_step_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrows : ∀ p ∈ supportCol3RowsN5,
      thirdAbsoluteMoment P ≤ p.1.toReal → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ p.2.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (7361 / 4000)) :
    normalizedScore P 5 < (4097 / 10000 : ℝ) := by
  have hn_mem : (5 : ℕ) ∈ supCol3N5Cover.ns := List.Mem.head []
  have hlo : supCol3N5Cover.rhoStart.toReal = (6 / 5 : ℝ) := by
    change (URat.mk 6 5).toReal = (6 / 5 : ℝ); norm_num [URat.toReal]
  have hhi : supCol3N5Cover.rhoEnd.toReal = (7361 / 4000 : ℝ) := by
    change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
  have htgt : supCol3N5Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supCol3N5Cover.rhoStart.toReal supCol3N5Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
    supCol3N5Cover_ok supCol3N5_stepR hn_mem hρ' hrows

/-! ## 3. Shevtsova-Free `n = 4` Tail Elimination and Complete Optimizer Localization -/

/-- Unconditional four-summand Cantelli exclusion at target `256 / 625 = 0.4096`:
whenever `1355 / 512 < thirdAbsoluteMoment P` (`1355 / 512 = 2.646484375 < 27 / 10`),
`normalizedScore P 4 < 256 / 625`. -/
theorem StandardizedLaw.normalizedScore_four_lt_256_div_625_of_cantelli
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : (1355 / 512 : ℝ) < thirdAbsoluteMoment P) :
    normalizedScore P 4 < (256 / 625 : ℝ) := by
  unfold normalizedScore
  have hpos_ρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hk := hP.kolmogorovDistance_le_271_div_500 (by decide : 0 < 4)
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hsqrt4, div_lt_iff₀ hpos_ρ]
  linarith

/-- The 3-row `(rhoCap, R₀)` support table for `n = 4` on `[979013/533000, 27/10]`. -/
def supportTailRowsN4 : List (URat × URat) :=
  [(⟨2, 1⟩, ⟨9, 2⟩), (⟨9, 4⟩, ⟨5, 1⟩), (⟨27, 10⟩, ⟨6, 1⟩)]

private theorem supTailN4_stepR :
    allBoolList (checkStepRadiusTable supportTailRowsN4) supTailN4Cover.strips = true := by
  prawitz_kernel_rfl

/-- **Shevtsova-free `n = 4` third-moment confinement (`j:finite:n4-localization`):**
under `optimalConstant 3 ≤ finiteConstK3` and `256 / 625 < optimalConstant 4`, every positive
closed-CDF maximizing pair `(P, H)` for `optimalConstant 4` satisfies
`thirdAbsoluteMoment P < 979013 / 533000` (`< 46 / 25 = 1.84`). -/
theorem n4_thirdAbsoluteMoment_lt_of_attains
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4) :
    thirdAbsoluteMoment P < (979013 / 533000 : ℝ) := by
  by_contra hge
  have hρ_lo : (979013 / 533000 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
  have hC4_le : optimalConstant 4 ≤ normalizedScore P 4 :=
    optimalConstant_le_normalizedScore_of_rawRatio hP (by decide) (by simpa using hmax)
  have hlt : normalizedScore P 4 < (256 / 625 : ℝ) := by
    rcases le_or_gt (thirdAbsoluteMoment P) (27 / 10 : ℝ) with hρ_hi | hρ_gt
    · have hn_mem : (4 : ℕ) ∈ supTailN4Cover.ns := List.Mem.head []
      have hlo : supTailN4Cover.rhoStart.toReal = (979013 / 533000 : ℝ) := by
        change (URat.mk 979013 533000).toReal = (979013 / 533000 : ℝ); norm_num [URat.toReal]
      have hhi : supTailN4Cover.rhoEnd.toReal = (27 / 10 : ℝ) := by
        change (URat.mk 27 10).toReal = (27 / 10 : ℝ); norm_num [URat.toReal]
      have htgt : supTailN4Cover.target.toReal = (256 / 625 : ℝ) := by
        change (URat.mk 256 625).toReal = (256 / 625 : ℝ); norm_num [URat.toReal]
      have hρ' : thirdAbsoluteMoment P ∈
          Set.Icc supTailN4Cover.rhoStart.toReal supTailN4Cover.rhoEnd.toReal := by
        rw [hlo, hhi]; exact ⟨hρ_lo, hρ_hi⟩
      rw [← htgt]
      refine hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
        supTailN4Cover_ok supTailN4_stepR hn_mem hρ' ?_
      intro p hp hrp
      change p ∈ [(⟨2, 1⟩, ⟨9, 2⟩), (⟨9, 4⟩, ⟨5, 1⟩), (⟨27, 10⟩, ⟨6, 1⟩)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · have hr2 : thirdAbsoluteMoment P ≤ 2 := by simpa [URat.toReal] using hrp
        simpa [URat.toReal] using n4_support_abs_lt_of_rho_le_two hK3 hC4 hP hmax hr2
      · have hr94 : thirdAbsoluteMoment P ≤ (9 / 4 : ℝ) := by
          have : (⟨9, 4⟩ : URat).toReal = (9 / 4 : ℝ) := by norm_num [URat.toReal]
          linarith
        simpa [URat.toReal] using n4_support_abs_lt_of_rho_le_nine_fourths hK3 hC4 hP hmax hr94
      · have hr27 : thirdAbsoluteMoment P ≤ (27 / 10 : ℝ) := by
          have : (⟨27, 10⟩ : URat).toReal = (27 / 10 : ℝ) := by norm_num [URat.toReal]
          linarith
        simpa [URat.toReal] using n4_support_abs_lt_of_rho_le_27_div_10 hK3 hC4 hP hmax hr27
    · exact hP.normalizedScore_four_lt_256_div_625_of_cantelli (by linarith)
  linarith

/-- **Complete Shevtsova-free `n = 4` optimizer localization (`j:finite:n4-localization`):**
eliminates the `thirdAbsoluteMoment P < 46 / 25` premise of `n4_optimizer_localization`. -/
theorem n4_optimizer_localization_unrestricted
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4) :
    thirdAbsoluteMoment P < (979013 / 533000 : ℝ) ∧
      n4RefW P ∈ Ioc (625 / 2116 : ℝ) 1 ∧
      |signedSecondMoment P| < (321 / 500 : ℝ) ∧
      (P : Measure ℝ).support ⊆ Ioo (-(101 / 25 : ℝ)) (101 / 25 : ℝ) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (17 / 4 : ℝ)) ∧
      |signedSecondMoment P| ≤ (13 / 20 : ℝ) := by
  have hρ := n4_thirdAbsoluteMoment_lt_of_attains hK3 hC4 hP hmax
  have hρ46 : thirdAbsoluteMoment P < (46 / 25 : ℝ) := by linarith
  exact ⟨hρ, n4_optimizer_localization hK3 hC4 hP hmax hρ46⟩

/-! ## 4. Complete Shevtsova-Free Optimizer `ρ`-Localization Across `5 ≤ n ≤ 39` -/

/-- The 4-row `(rhoCap, R₀)` upper-tail support table for `5 ≤ n ≤ 9` on `[7361/4000, 3]`. -/
def supportTailRowsN5To9A : List (URat × URat) :=
  [(⟨2, 1⟩, ⟨41, 10⟩), (⟨9, 4⟩, ⟨9, 2⟩), (⟨5, 2⟩, ⟨49, 10⟩), (⟨3, 1⟩, ⟨57, 10⟩)]

private theorem supTailN5To9A_stepR :
    allBoolList (checkStepRadiusTable supportTailRowsN5To9A) supTailN5To9ACover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9B_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨31, 5⟩ s.R) supTailN5To9BCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9C_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨33, 5⟩ s.R) supTailN5To9CCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9D_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨7, 1⟩ s.R) supTailN5To9DCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9E_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨73, 10⟩ s.R) supTailN5To9ECover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14A_linR :
    allBoolList checkLinearTailRadius supTailN10To14ACover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14B_linR :
    allBoolList checkLinearTailRadius supTailN10To14BCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19_linR :
    allBoolList checkLinearTailRadius supTailN15To19Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24_linR :
    allBoolList checkLinearTailRadius supTailN20To24Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31_linR :
    allBoolList checkLinearTailRadius supTailN25To31Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39_linR :
    allBoolList checkLinearTailRadius supTailN32To39Cover.strips = true := by
  prawitz_kernel_rfl

private theorem tailN5To9A_score_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (7361 / 4000 : ℝ) 3) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ supTailN5To9ACover.ns := by
    have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supTailN5To9ACover]
  have hlo : supTailN5To9ACover.rhoStart.toReal = (7361 / 4000 : ℝ) := by
    change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
  have hhi : supTailN5To9ACover.rhoEnd.toReal = (3 : ℝ) := by
    change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
  have htgt : supTailN5To9ACover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supTailN5To9ACover.rhoStart.toReal supTailN5To9ACover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  refine hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
    supTailN5To9ACover_ok supTailN5To9A_stepR hn_mem hρ' ?_
  intro p hp hrp
  change p ∈ [(⟨2, 1⟩, ⟨41, 10⟩), (⟨9, 4⟩, ⟨9, 2⟩), (⟨5, 2⟩, ⟨49, 10⟩), (⟨3, 1⟩, ⟨57, 10⟩)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have hr : thirdAbsoluteMoment P ≤ 2 := by simpa [URat.toReal] using hrp
    have hae := ae_abs_le_of_support_lt fun y hy =>
      support_abs_lt_five_to_nine_le_2 hP hn5 hn9 hA hC hmax hr hy
    have hR : (⟨41, 10⟩ : URat).toReal = (41 / 10 : ℝ) := by norm_num [URat.toReal]
    rwa [hR]
  · have hr : thirdAbsoluteMoment P ≤ (9 / 4 : ℝ) := by
      have : (⟨9, 4⟩ : URat).toReal = (9 / 4 : ℝ) := by norm_num [URat.toReal]
      linarith
    have hae := ae_abs_le_of_support_lt fun y hy =>
      support_abs_lt_five_to_nine_le_9_4 hP hn5 hn9 hA hC hmax hr hy
    have hR : (⟨9, 2⟩ : URat).toReal = (9 / 2 : ℝ) := by norm_num [URat.toReal]
    rwa [hR]
  · have hr : thirdAbsoluteMoment P ≤ (5 / 2 : ℝ) := by
      have : (⟨5, 2⟩ : URat).toReal = (5 / 2 : ℝ) := by norm_num [URat.toReal]
      linarith
    have hae := ae_abs_le_of_support_lt fun y hy =>
      support_abs_lt_five_to_nine_le_5_2 hP hn5 hn9 hA hC hmax hr hy
    have hR : (⟨49, 10⟩ : URat).toReal = (49 / 10 : ℝ) := by norm_num [URat.toReal]
    rwa [hR]
  · have hr : thirdAbsoluteMoment P ≤ 3 := by simpa [URat.toReal] using hrp
    have hae := ae_abs_le_of_support_lt fun y hy =>
      support_abs_lt_five_to_nine_le_3 hP hn5 hn9 hA hC hmax hr hy
    have hR : (⟨57, 10⟩ : URat).toReal = (57 / 10 : ℝ) := by norm_num [URat.toReal]
    rwa [hR]

/-- **Shevtsova-free `n = 5` optimizer localization (`j:finite:region-table`, row `5`):**
every positive closed-CDF maximizing pair `(P, H)` at `n = 5` under
`optimalConstant 4 ≤ esseenConstant < optimalConstant 5` satisfies
`thirdAbsoluteMoment P < 6 / 5` and `∀ y ∈ supp P, |y| < 99 / 40`. -/
theorem n5_thirdAbsoluteMoment_lt_six_fifths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5) :
    thirdAbsoluteMoment P < (6 / 5 : ℝ) ∧
      ∀ y ∈ (P : Measure ℝ).support, |y| < (99 / 40 : ℝ) := by
  have hρ_lt : thirdAbsoluteMoment P < (6 / 5 : ℝ) := by
    by_contra hge
    have hρ_lo : (6 / 5 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant 5 ≤ normalizedScore P 5 :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by decide) (by simpa using hmax)
    have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
    have hlt : normalizedScore P 5 < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (7361 / 4000 : ℝ) with h1 | h1
      · refine hP.normalizedScore_five_lt_fourier_cap_of_step_support ?_ ⟨hρ_lo, h1⟩
        intro p hp hrp
        change p ∈ [(⟨5, 4⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨117, 40⟩), (⟨3, 2⟩, ⟨25, 8⟩),
          (⟨8, 5⟩, ⟨133, 40⟩), (⟨17, 10⟩, ⟨7, 2⟩), (⟨7361, 4000⟩, ⟨15, 4⟩)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · have hr : thirdAbsoluteMoment P ≤ (5 / 4 : ℝ) := by
            have : (⟨5, 4⟩ : URat).toReal = (5 / 4 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy => support_abs_lt_five_le_5_4 hP hA hC hmax hr hy
          have hR : (⟨13, 5⟩ : URat).toReal = (13 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (7 / 5 : ℝ) := by
            have : (⟨7, 5⟩ : URat).toReal = (7 / 5 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy => support_abs_lt_five_le_7_5 hP hA hC hmax hr hy
          have hR : (⟨117, 40⟩ : URat).toReal = (117 / 40 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (3 / 2 : ℝ) := by
            have : (⟨3, 2⟩ : URat).toReal = (3 / 2 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy => support_abs_lt_five_le_3_2 hP hA hC hmax hr hy
          have hR : (⟨25, 8⟩ : URat).toReal = (25 / 8 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (8 / 5 : ℝ) := by
            have : (⟨8, 5⟩ : URat).toReal = (8 / 5 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy => support_abs_lt_five_le_8_5 hP hA hC hmax hr hy
          have hR : (⟨133, 40⟩ : URat).toReal = (133 / 40 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (17 / 10 : ℝ) := by
            have : (⟨17, 10⟩ : URat).toReal = (17 / 10 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy => support_abs_lt_five_le_17_10 hP hA hC hmax hr hy
          have hR : (⟨7, 2⟩ : URat).toReal = (7 / 2 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (7361 / 4000 : ℝ) := by
            have : (⟨7361, 4000⟩ : URat).toReal = (7361 / 4000 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_five_le_7361_4000 hP hA hC hmax hr hy
          have hR : (⟨15, 4⟩ : URat).toReal = (15 / 4 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
      · rcases le_or_gt (thirdAbsoluteMoment P) (3 : ℝ) with h2 | h2
        · exact tailN5To9A_score_lt hP (by decide) (by decide) hA hC (by simpa using hmax) ⟨h1.le, h2⟩
        · have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((5 : ℕ) : ℝ) < 3 :=
            cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
          exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h2)
    linarith
  exact ⟨hρ_lt, fun y hy => support_abs_lt_five_le_6_5 hP hA hC hmax hρ_lt.le hy⟩

/-- **Shevtsova-free `6 ≤ n ≤ 9` optimizer localization (`j:finite:region-table`, row `6--9`):**
every positive closed-CDF maximizing pair `(P, H)` at `6 ≤ n ≤ 9` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 237 / 200` and `∀ y ∈ supp P, |y| < 5 / 2`. -/
theorem n6_to_9_thirdAbsoluteMoment_lt_237_div_200
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn6 : 6 ≤ n) (hn9 : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (237 / 200 : ℝ) ∧
      ∀ y ∈ (P : Measure ℝ).support, |y| < (5 / 2 : ℝ) := by
  have hρ_lt : thirdAbsoluteMoment P < (237 / 200 : ℝ) := by
    by_contra hge
    have hρ_lo : (237 / 200 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant n ≤ normalizedScore P n :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
    have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
    have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (7361 / 4000 : ℝ) with h1 | h1
      · refine hP.normalizedScore_six_to_nine_lt_fourier_cap_of_step_support ⟨hn6, hn9⟩ ?_ ⟨hρ_lo, h1⟩
        intro p hp hrp
        change p ∈ [(⟨6, 5⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨3, 1⟩), (⟨3, 2⟩, ⟨16, 5⟩),
          (⟨8, 5⟩, ⟨17, 5⟩), (⟨17, 10⟩, ⟨18, 5⟩), (⟨7361, 4000⟩, ⟨19, 5⟩)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · have hr : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ) := by
            have : (⟨6, 5⟩ : URat).toReal = (6 / 5 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_6_5 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨13, 5⟩ : URat).toReal = (13 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (7 / 5 : ℝ) := by
            have : (⟨7, 5⟩ : URat).toReal = (7 / 5 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_7_5 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨3, 1⟩ : URat).toReal = (3 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (3 / 2 : ℝ) := by
            have : (⟨3, 2⟩ : URat).toReal = (3 / 2 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_3_2 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨16, 5⟩ : URat).toReal = (16 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (8 / 5 : ℝ) := by
            have : (⟨8, 5⟩ : URat).toReal = (8 / 5 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_8_5 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨17, 5⟩ : URat).toReal = (17 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (17 / 10 : ℝ) := by
            have : (⟨17, 10⟩ : URat).toReal = (17 / 10 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_17_10 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨18, 5⟩ : URat).toReal = (18 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
        · have hr : thirdAbsoluteMoment P ≤ (7361 / 4000 : ℝ) := by
            have : (⟨7361, 4000⟩ : URat).toReal = (7361 / 4000 : ℝ) := by norm_num [URat.toReal]
            linarith
          have hae := ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_six_to_nine_le_7361_4000 hP hn6 hn9 hA hC hmax hr hy
          have hR : (⟨19, 5⟩ : URat).toReal = (19 / 5 : ℝ) := by norm_num [URat.toReal]
          rwa [hR]
      · rcases le_or_gt (thirdAbsoluteMoment P) (3 : ℝ) with h2 | h2
        · exact tailN5To9A_score_lt hP (by omega) hn9 hA hC hmax ⟨h1.le, h2⟩
        · rcases le_or_gt (thirdAbsoluteMoment P) (33 / 10 : ℝ) with h3 | h3
          · have hn_mem : n ∈ supTailN5To9BCover.ns := by
              have hc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
              rcases hc with rfl | rfl | rfl | rfl <;> simp [supTailN5To9BCover]
            have hlo : supTailN5To9BCover.rhoStart.toReal = (3 : ℝ) := by
              change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN5To9BCover.rhoEnd.toReal = (33 / 10 : ℝ) := by
              change (URat.mk 33 10).toReal = (33 / 10 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN5To9BCover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have hR : (⟨31, 5⟩ : URat).toReal = (31 / 5 : ℝ) := by norm_num [URat.toReal]
            have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨31, 5⟩ : URat).toReal := by
              rw [hR]
              exact ae_abs_le_of_support_lt fun y hy =>
                support_abs_lt_six_to_nine_le_33_10 hP hn6 hn9 hA hC hmax h3 hy
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN5To9BCover.rhoStart.toReal supTailN5To9BCover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
              supTailN5To9BCover_ok supTailN5To9B_constR (by decide) hn_mem hae hρ'
          · by_cases hn_eq6 : n = 6
            · subst hn_eq6
              have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((6 : ℕ) : ℝ) < 33 / 10 :=
                cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
              exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h3)
            · have hn7 : 7 ≤ n := by omega
              rcases le_or_gt (thirdAbsoluteMoment P) (71 / 20 : ℝ) with h4 | h4
              · have hn_mem : n ∈ supTailN5To9CCover.ns := by
                  have hc : n = 7 ∨ n = 8 ∨ n = 9 := by omega
                  rcases hc with rfl | rfl | rfl <;> simp [supTailN5To9CCover]
                have hlo : supTailN5To9CCover.rhoStart.toReal = (33 / 10 : ℝ) := by
                  change (URat.mk 33 10).toReal = (33 / 10 : ℝ); norm_num [URat.toReal]
                have hhi : supTailN5To9CCover.rhoEnd.toReal = (71 / 20 : ℝ) := by
                  change (URat.mk 71 20).toReal = (71 / 20 : ℝ); norm_num [URat.toReal]
                have htgt : supTailN5To9CCover.target.toReal = (4097 / 10000 : ℝ) := by
                  change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                have hR : (⟨33, 5⟩ : URat).toReal = (33 / 5 : ℝ) := by norm_num [URat.toReal]
                have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨33, 5⟩ : URat).toReal := by
                  rw [hR]
                  exact ae_abs_le_of_support_lt fun y hy =>
                    support_abs_lt_seven_to_nine_le_71_20 hP hn7 hn9 hA hC hmax h4 hy
                have hρ' : thirdAbsoluteMoment P ∈
                    Set.Icc supTailN5To9CCover.rhoStart.toReal supTailN5To9CCover.rhoEnd.toReal := by
                  rw [hlo, hhi]; exact ⟨h3.le, h4⟩
                rw [← htgt]
                exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                  supTailN5To9CCover_ok supTailN5To9C_constR (by decide) hn_mem hae hρ'
              · by_cases hn_eq7 : n = 7
                · subst hn_eq7
                  have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((7 : ℕ) : ℝ) < 71 / 20 :=
                    cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                  exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h4)
                · have hn8 : 8 ≤ n := by omega
                  rcases le_or_gt (thirdAbsoluteMoment P) (19 / 5 : ℝ) with h5 | h5
                  · have hn_mem : n ∈ supTailN5To9DCover.ns := by
                      have hc : n = 8 ∨ n = 9 := by omega
                      rcases hc with rfl | rfl <;> simp [supTailN5To9DCover]
                    have hlo : supTailN5To9DCover.rhoStart.toReal = (71 / 20 : ℝ) := by
                      change (URat.mk 71 20).toReal = (71 / 20 : ℝ); norm_num [URat.toReal]
                    have hhi : supTailN5To9DCover.rhoEnd.toReal = (19 / 5 : ℝ) := by
                      change (URat.mk 19 5).toReal = (19 / 5 : ℝ); norm_num [URat.toReal]
                    have htgt : supTailN5To9DCover.target.toReal = (4097 / 10000 : ℝ) := by
                      change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                    have hR : (⟨7, 1⟩ : URat).toReal = (7 : ℝ) := by norm_num [URat.toReal]
                    have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨7, 1⟩ : URat).toReal := by
                      rw [hR]
                      exact ae_abs_le_of_support_lt fun y hy =>
                        support_abs_lt_eight_to_nine_le_19_5 hP hn8 hn9 hA hC hmax h5 hy
                    have hρ' : thirdAbsoluteMoment P ∈
                        Set.Icc supTailN5To9DCover.rhoStart.toReal supTailN5To9DCover.rhoEnd.toReal := by
                      rw [hlo, hhi]; exact ⟨h4.le, h5⟩
                    rw [← htgt]
                    exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                      supTailN5To9DCover_ok supTailN5To9D_constR (by decide) hn_mem hae hρ'
                  · by_cases hn_eq8 : n = 8
                    · subst hn_eq8
                      have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ) < 19 / 5 :=
                        cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                      exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h5)
                    · have hn_eq9 : n = 9 := by omega
                      subst hn_eq9
                      rcases le_or_gt (thirdAbsoluteMoment P) (4 : ℝ) with h6 | h6
                      · have hn_mem : (9 : ℕ) ∈ supTailN5To9ECover.ns := List.Mem.head []
                        have hlo : supTailN5To9ECover.rhoStart.toReal = (19 / 5 : ℝ) := by
                          change (URat.mk 19 5).toReal = (19 / 5 : ℝ); norm_num [URat.toReal]
                        have hhi : supTailN5To9ECover.rhoEnd.toReal = (4 : ℝ) := by
                          change (URat.mk 4 1).toReal = (4 : ℝ); norm_num [URat.toReal]
                        have htgt : supTailN5To9ECover.target.toReal = (4097 / 10000 : ℝ) := by
                          change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                        have hR : (⟨73, 10⟩ : URat).toReal = (73 / 10 : ℝ) := by norm_num [URat.toReal]
                        have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨73, 10⟩ : URat).toReal := by
                          rw [hR]
                          exact ae_abs_le_of_support_lt fun y hy =>
                            support_abs_lt_nine_le_4 hP hA hC (by simpa using hmax) h6 hy
                        have hρ' : thirdAbsoluteMoment P ∈
                            Set.Icc supTailN5To9ECover.rhoStart.toReal supTailN5To9ECover.rhoEnd.toReal := by
                          rw [hlo, hhi]; exact ⟨h5.le, h6⟩
                        rw [← htgt]
                        exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                          supTailN5To9ECover_ok supTailN5To9E_constR (by decide) hn_mem hae hρ'
                      · have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((9 : ℕ) : ℝ) < 4 :=
                          cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                        exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h6)
    linarith
  exact ⟨hρ_lt, fun y hy => support_abs_lt_six_to_nine_le_237_200 hP hn6 hn9 hA hC hmax hρ_lt.le hy⟩

/-- **Shevtsova-free `10 ≤ n ≤ 14` optimizer localization (`j:finite:region-table`, row `10--14`):**
every positive closed-CDF maximizing pair `(P, H)` at `10 ≤ n ≤ 14` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 23 / 20` and `∀ y ∈ supp P, |y| < 12 / 5`. -/
theorem n10_to_14_thirdAbsoluteMoment_lt_23_div_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn10 : 10 ≤ n) (hn14 : n ≤ 14)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (23 / 20 : ℝ) ∧
      ∀ y ∈ (P : Measure ℝ).support, |y| < (12 / 5 : ℝ) := by
  have hρ_lt : thirdAbsoluteMoment P < (23 / 20 : ℝ) := by
    by_contra hge
    have hρ_lo : (23 / 20 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant n ≤ normalizedScore P n :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
    have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
    have hC256 : (256 / 625 : ℝ) ≤ optimalConstant n := by linarith
    have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (71 / 50 : ℝ) with h1 | h1
      · have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ) :=
          ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_ten_to_fourteen_le_71_50 hP hn10 hn14 hA hC hmax h1 hy
        exact hP.normalizedScore_ten_to_fourteen_lt_fourier_cap_of_abs_le_three ⟨hn10, hn14⟩ hae ⟨hρ_lo, h1⟩
      · rcases le_or_gt (thirdAbsoluteMoment P) (15 / 8 : ℝ) with h2 | h2
        · exact hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨hn10, hn14⟩ ⟨h1.le, h2⟩
        · rcases le_or_gt (thirdAbsoluteMoment P) (21 / 5 : ℝ) with h3 | h3
          · have hn_mem : n ∈ supTailN10To14ACover.ns := by
              have hc : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supTailN10To14ACover]
            have hlo : supTailN10To14ACover.rhoStart.toReal = (15 / 8 : ℝ) := by
              change (URat.mk 15 8).toReal = (15 / 8 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN10To14ACover.rhoEnd.toReal = (21 / 5 : ℝ) := by
              change (URat.mk 21 5).toReal = (21 / 5 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN10To14ACover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN10To14ACover.rhoStart.toReal supTailN10To14ACover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
              supTailN10To14ACover_ok supTailN10To14A_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
          · by_cases hn_eq10 : n = 10
            · subst hn_eq10
              have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) < 21 / 5 :=
                cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
              exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h3)
            · rcases le_or_gt (thirdAbsoluteMoment P) (5 : ℝ) with h4 | h4
              · have hn_mem : n ∈ supTailN10To14BCover.ns := by
                  have hc : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
                  rcases hc with rfl | rfl | rfl | rfl <;> simp [supTailN10To14BCover]
                have hlo : supTailN10To14BCover.rhoStart.toReal = (21 / 5 : ℝ) := by
                  change (URat.mk 21 5).toReal = (21 / 5 : ℝ); norm_num [URat.toReal]
                have hhi : supTailN10To14BCover.rhoEnd.toReal = (5 : ℝ) := by
                  change (URat.mk 5 1).toReal = (5 : ℝ); norm_num [URat.toReal]
                have htgt : supTailN10To14BCover.target.toReal = (4097 / 10000 : ℝ) := by
                  change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                have hρ' : thirdAbsoluteMoment P ∈
                    Set.Icc supTailN10To14BCover.rhoStart.toReal supTailN10To14BCover.rhoEnd.toReal := by
                  rw [hlo, hhi]; exact ⟨h3.le, h4⟩
                rw [← htgt]
                exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
                  supTailN10To14BCover_ok supTailN10To14B_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
              · have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((14 : ℕ) : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast hn14)
                have hcant14 : (5420 / 4097 : ℝ) * Real.sqrt ((14 : ℕ) : ℝ) < 5 :=
                  cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                have hcant : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < 5 :=
                  (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_lt hcant14
                exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by omega) (hcant.trans h4)
    linarith
  exact ⟨hρ_lt, fun y hy => support_abs_lt_six_to_fourteen_le_23_20 hP (by omega) hn14 hA hC hmax hρ_lt.le hy⟩

/-- **Shevtsova-free `15 ≤ n ≤ 19` optimizer localization (`j:finite:region-table`, row `15--19`):**
every positive closed-CDF maximizing pair `(P, H)` at `15 ≤ n ≤ 19` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 23 / 20` and `∀ y ∈ supp P, |y| < 3`. -/
theorem n15_to_19_thirdAbsoluteMoment_lt_23_div_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (23 / 20 : ℝ) ∧
      ∀ y ∈ (P : Measure ℝ).support, |y| < (3 : ℝ) := by
  have hρ_lt : thirdAbsoluteMoment P < (23 / 20 : ℝ) := by
    by_contra hge
    have hρ_lo : (23 / 20 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant n ≤ normalizedScore P n :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
    have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
    have hC256 : (256 / 625 : ℝ) ≤ optimalConstant n := by linarith
    have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (33 / 25 : ℝ) with h1 | h1
      · have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ) :=
          ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_fifteen_to_nineteen_le_33_25 hP hn15 hn19 hA hC hmax h1 hy
        exact hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap_of_abs_le_three ⟨hn15, hn19⟩ hae ⟨hρ_lo, h1⟩
      · rcases le_or_gt (thirdAbsoluteMoment P) (19 / 10 : ℝ) with h2 | h2
        · exact hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨hn15, hn19⟩ ⟨h1.le, h2⟩
        · rcases le_or_gt (thirdAbsoluteMoment P) (29 / 5 : ℝ) with h3 | h3
          · have hn_mem : n ∈ supTailN15To19Cover.ns := by
              have hc : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supTailN15To19Cover]
            have hlo : supTailN15To19Cover.rhoStart.toReal = (19 / 10 : ℝ) := by
              change (URat.mk 19 10).toReal = (19 / 10 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN15To19Cover.rhoEnd.toReal = (29 / 5 : ℝ) := by
              change (URat.mk 29 5).toReal = (29 / 5 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN15To19Cover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN15To19Cover.rhoStart.toReal supTailN15To19Cover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
              supTailN15To19Cover_ok supTailN15To19_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
          · have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((19 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hn19)
            have hcant19 : (5420 / 4097 : ℝ) * Real.sqrt ((19 : ℕ) : ℝ) < 29 / 5 :=
              cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
            have hcant : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < 29 / 5 :=
              (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_lt hcant19
            exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by omega) (hcant.trans h3)
    linarith
  refine ⟨hρ_lt, fun y hy => ?_⟩
  exact support_abs_lt_fifteen_to_nineteen_le_33_25 hP hn15 hn19 hA hC hmax (by linarith) hy

/-- **Shevtsova-free `20 ≤ n ≤ 24` optimizer localization (`j:finite:region-table`, row `20--24`):**
every positive closed-CDF maximizing pair `(P, H)` at `20 ≤ n ≤ 24` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 9 / 8` and `∀ y ∈ supp P, |y| < 3`. -/
theorem n20_to_24_thirdAbsoluteMoment_lt_nine_eighths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn20 : 20 ≤ n) (hn24 : n ≤ 24)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (9 / 8 : ℝ) ∧
      ∀ y ∈ (P : Measure ℝ).support, |y| < (3 : ℝ) := by
  have hρ_lt : thirdAbsoluteMoment P < (9 / 8 : ℝ) := by
    by_contra hge
    have hρ_lo : (9 / 8 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant n ≤ normalizedScore P n :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
    have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
    have hC256 : (256 / 625 : ℝ) ≤ optimalConstant n := by linarith
    have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (6 / 5 : ℝ) with h1 | h1
      · have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ) :=
          ae_abs_le_of_support_lt fun y hy =>
            support_abs_lt_twenty_to_twenty_four_le_6_5 hP hn20 hn24 hA hC hmax h1 hy
        exact hP.normalizedScore_twenty_to_twenty_four_lt_fourier_cap_of_abs_le_three ⟨hn20, hn24⟩ hae ⟨hρ_lo, h1⟩
      · rcases le_or_gt (thirdAbsoluteMoment P) (19 / 10 : ℝ) with h2 | h2
        · exact hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨hn20, by omega⟩ ⟨h1.le, h2⟩
        · rcases le_or_gt (thirdAbsoluteMoment P) (13 / 2 : ℝ) with h3 | h3
          · have hn_mem : n ∈ supTailN20To24Cover.ns := by
              have hc : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supTailN20To24Cover]
            have hlo : supTailN20To24Cover.rhoStart.toReal = (19 / 10 : ℝ) := by
              change (URat.mk 19 10).toReal = (19 / 10 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN20To24Cover.rhoEnd.toReal = (13 / 2 : ℝ) := by
              change (URat.mk 13 2).toReal = (13 / 2 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN20To24Cover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN20To24Cover.rhoStart.toReal supTailN20To24Cover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
              supTailN20To24Cover_ok supTailN20To24_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
          · have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((24 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hn24)
            have hcant24 : (5420 / 4097 : ℝ) * Real.sqrt ((24 : ℕ) : ℝ) < 13 / 2 :=
              cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
            have hcant : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < 13 / 2 :=
              (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_lt hcant24
            exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by omega) (hcant.trans h3)
    linarith
  refine ⟨hρ_lt, fun y hy => ?_⟩
  exact support_abs_lt_twenty_to_twenty_four_le_6_5 hP hn20 hn24 hA hC hmax (by linarith) hy

/-- **Shevtsova-free `25 ≤ n ≤ 39` optimizer localization (`j:finite:region-table`, rows `25--34` & `35--39`):**
every positive closed-CDF maximizing pair `(P, H)` at `25 ≤ n ≤ 39` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 6 / 5`. -/
theorem n25_to_39_thirdAbsoluteMoment_lt_six_fifths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn25 : 25 ≤ n) (hn39 : n ≤ 39)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (6 / 5 : ℝ) := by
  by_contra hge
  have hρ_lo : (6 / 5 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
  have hC_le : optimalConstant n ≤ normalizedScore P n :=
    optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
  have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
  have hC256 : (256 / 625 : ℝ) ≤ optimalConstant n := by linarith
  have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
    rcases le_or_gt (thirdAbsoluteMoment P) (19 / 10 : ℝ) with h1 | h1
    · exact hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by omega, hn39⟩ ⟨hρ_lo, h1⟩
    · by_cases hn31 : n ≤ 31
      · rcases le_or_gt (thirdAbsoluteMoment P) (37 / 5 : ℝ) with h2 | h2
        · have hn_mem : n ∈ supTailN25To31Cover.ns := by
            have hc : n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [supTailN25To31Cover]
          have hlo : supTailN25To31Cover.rhoStart.toReal = (19 / 10 : ℝ) := by
            change (URat.mk 19 10).toReal = (19 / 10 : ℝ); norm_num [URat.toReal]
          have hhi : supTailN25To31Cover.rhoEnd.toReal = (37 / 5 : ℝ) := by
            change (URat.mk 37 5).toReal = (37 / 5 : ℝ); norm_num [URat.toReal]
          have htgt : supTailN25To31Cover.target.toReal = (4097 / 10000 : ℝ) := by
            change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
          have hρ' : thirdAbsoluteMoment P ∈
              Set.Icc supTailN25To31Cover.rhoStart.toReal supTailN25To31Cover.rhoEnd.toReal := by
            rw [hlo, hhi]; exact ⟨h1.le, h2⟩
          rw [← htgt]
          exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
            supTailN25To31Cover_ok supTailN25To31_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
        · have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((31 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hn31)
          have hcant31 : (5420 / 4097 : ℝ) * Real.sqrt ((31 : ℕ) : ℝ) < 37 / 5 :=
            cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
          have hcant : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < 37 / 5 :=
            (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_lt hcant31
          exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by omega) (hcant.trans h2)
      · rcases le_or_gt (thirdAbsoluteMoment P) (83 / 10 : ℝ) with h2 | h2
        · have hn_mem : n ∈ supTailN32To39Cover.ns := by
            have hc : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [supTailN32To39Cover]
          have hlo : supTailN32To39Cover.rhoStart.toReal = (19 / 10 : ℝ) := by
            change (URat.mk 19 10).toReal = (19 / 10 : ℝ); norm_num [URat.toReal]
          have hhi : supTailN32To39Cover.rhoEnd.toReal = (83 / 10 : ℝ) := by
            change (URat.mk 83 10).toReal = (83 / 10 : ℝ); norm_num [URat.toReal]
          have htgt : supTailN32To39Cover.target.toReal = (4097 / 10000 : ℝ) := by
            change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
          have hρ' : thirdAbsoluteMoment P ∈
              Set.Icc supTailN32To39Cover.rhoStart.toReal supTailN32To39Cover.rhoEnd.toReal := by
            rw [hlo, hhi]; exact ⟨h1.le, h2⟩
          rw [← htgt]
          exact normalizedScore_lt_of_checkSupportCoverSpec_linearTailR
            supTailN32To39Cover_ok supTailN32To39_linR hn_mem (by omega) hP hA hC.le hC256 hmax hρ'
        · have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((39 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hn39)
          have hcant39 : (5420 / 4097 : ℝ) * Real.sqrt ((39 : ℕ) : ℝ) < 83 / 10 :=
            cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
          have hcant : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < 83 / 10 :=
            (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_lt hcant39
          exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by omega) (hcant.trans h2)
  linarith

end BerryEsseen

end

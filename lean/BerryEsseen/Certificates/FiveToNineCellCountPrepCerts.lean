module

public import BerryEsseen.Certificates.FiveToNineCellRefineCerts

/-!
# Soundness of 16-Vertex Trapezoid Precomputation (`CellCountPrecompDI`, `n = 5..9`)

Proves real-arithmetic soundness for Section 6 (`binomTerm5To9DI`, `binomPmfBounds5To9DI`,
`binomCdfHi5To9DI`, `oneSidedMgfValDeriv5To9DI`, `cubicSecantQ5To9DI`,
`quasiconcaveCubicCoeffs5To9DI`, `concaveF2Lo5To9DI`, and `buildCellCountPrecomp5To9DI`)
of `FiveToNineCellDefs.lean`, packaging all cell-level invariants into
`ValidCellCountPrecomp5To9` for consumption by `FiveToNineCellCerts.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Auxiliary Constants (`target4097Lo`, `phi0Hi5To9I`, `phi1Hi5To9I`, `kQuarticHi5To9I`) -/

theorem target4097Lo_le : target4097Lo.toReal ≤ 4097 / 10000 := by
  simpa [target4097Lo, URat.toReal] using
    (DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)).1

theorem phi0Hi5To9I_lo_ge : gaussianPDFReal 0 1 0 ≤ phi0Hi5To9I.lo.toReal := by
  have hnd := (lookupTransDI_sound validTransTable_512 (Nat.zero_le 512)).2.1
  have hble : SInt.ble (lookupTransDI transNodesTree512 transNode512 0).pdfI.hi
      phi0Hi5To9I.lo = true := by prawitz_kernel_rfl
  simpa using hnd.2.trans ((SInt.ble_iff _ _).mp hble)

theorem phi0Hi5To9I_mem_self : phi0Hi5To9I.mem phi0Hi5To9I.lo.toReal := by
  have hm := DInterval.mem_ofURat (q := ⟨39894229, 100000000⟩) (by decide)
  exact ⟨le_rfl, hm.1.trans hm.2⟩

theorem phi1Hi5To9I_lo_ge : gaussianPDFReal 0 1 1 ≤ phi1Hi5To9I.lo.toReal := by
  have hnd := (lookupTransDI_sound validTransTable_512 (by decide : 128 ≤ 512)).2.1
  have hble : SInt.ble (lookupTransDI transNodesTree512 transNode512 128).pdfI.hi
      phi1Hi5To9I.lo = true := by prawitz_kernel_rfl
  rw [show ((128 : Nat) : ℝ) / 128 = 1 by norm_num] at hnd
  exact hnd.2.trans ((SInt.ble_iff _ _).mp hble)

theorem phi1Hi5To9I_mem_self : phi1Hi5To9I.mem phi1Hi5To9I.lo.toReal := by
  have hm := DInterval.mem_ofURat (q := ⟨24197073, 100000000⟩) (by decide)
  exact ⟨le_rfl, hm.1.trans hm.2⟩

theorem kQuarticHi5To9I_mem :
    ∃ K_hi : ℝ, outgoingQuarticK ≤ K_hi ∧ kQuarticHi5To9I.mem K_hi := by
  refine ⟨(⟨48480762114, 10000000000⟩ : URat).toReal, ?_,
    DInterval.mem_ofURat (q := ⟨48480762114, 10000000000⟩) (by decide)⟩
  have hk := mem_quarticKDI.2
  have hble : SInt.ble quarticKDI.hi kQuarticHi5To9I.lo = true := by prawitz_kernel_rfl
  have hm := (DInterval.mem_ofURat (q := ⟨48480762114, 10000000000⟩) (by decide)).1
  exact hk.trans (((SInt.ble_iff _ _).mp hble).trans hm)

theorem convex_sum_nonneg {ι : Type*} (V : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ V, 0 ≤ w i) (hsum : (∑ i ∈ V, w i) = 1) : V.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  simp at hsum

theorem fintype_grid16_nonempty : (Finset.univ : Finset (Fin 4 × Fin 4)).Nonempty :=
  ⟨((0 : Fin 4), (0 : Fin 4)), Finset.mem_univ _⟩

/-! ## 2. Binomial PMF & CDF, Quasiconcave Cubic, `concaveF2`, and Chernoff Helpers -/

theorem binomTerm5To9DI_sound (n : Nat) {pI : DInterval} {p : ℝ} (hp : pI.mem p) (j : Nat) :
    (binomTerm5To9DI n pI j).mem (signBinomWeight n p j) := by
  unfold binomTerm5To9DI signBinomWeight
  rw [forceHighNat_eq]
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hm := DInterval.mem_mulNat (Nat.choose n j)
    (DInterval.mem_mul (DInterval.mem_pow hp j)
      (DInterval.mem_pow (DInterval.mem_sub h1 hp) (n - j)))
  simpa [mul_assoc] using hm

theorem binomPmfBounds5To9DI_sound {n j : Nat} (hn : 0 < n) (hj : j ≤ n)
    {plU puU : URat} {plI puI : DInterval} {p : ℝ}
    (hpl_v : plU.valid = true) (hpu_v : puU.valid = true)
    (hpl0 : 0 ≤ plU.toReal) (hpu1 : puU.toReal ≤ 1)
    (hpl_m : plI.mem plU.toReal) (hpu_m : puI.mem puU.toReal)
    (hp : p ∈ Icc plU.toReal puU.toReal) :
    (binomPmfBounds5To9DI n plU puU plI puI j).mem (signBinomWeight n p j) := by
  unfold binomPmfBounds5To9DI
  have hn_beq : Nat.beq n 0 = false := by cases n with | zero => omega | succ _ => rfl
  simp only [hn_beq, Bool.false_eq_true, ↓reduceIte]
  have hvL := binomTerm5To9DI_sound n hpl_m j
  have hvU := binomTerm5To9DI_sound n hpu_m j
  have hlo_ge := binomial_term_ge_min_endpoints hj hpl0 hpu1 hp
  have hhi_le := binomial_term_le_mode_or_endpoints hn hj hpl0 hpu1 hp
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [SInt.toReal_min]
    exact (min_le_min hvL.1 hvU.1).trans hlo_ge
  · dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpl_d : (0 : ℝ) < (plU.den : ℝ) := plU.den_pos_of_valid hpl_v
    have hpu_d : (0 : ℝ) < (puU.den : ℝ) := puU.den_pos_of_valid hpu_v
    have hcond_iff :
        (Nat.ble (Nat.mul plU.num n) (Nat.mul j plU.den) &&
          Nat.ble (Nat.mul j puU.den) (Nat.mul puU.num n)) = true ↔
        (plU.toReal ≤ (j : ℝ) / (n : ℝ) ∧ (j : ℝ) / (n : ℝ) ≤ puU.toReal) := by
      simp only [Bool.and_eq_true, Nat.ble_eq, URat.toReal]
      rw [div_le_div_iff₀ hpl_d hn_pos, div_le_div_iff₀ hn_pos hpu_d]
      constructor
      · rintro ⟨h1, h2⟩
        have hc1 : ((Nat.mul plU.num n : Nat) : ℝ) ≤ ((Nat.mul j plU.den : Nat) : ℝ) := by exact_mod_cast h1
        have hc2 : ((Nat.mul j puU.den : Nat) : ℝ) ≤ ((Nat.mul puU.num n : Nat) : ℝ) := by exact_mod_cast h2
        change (plU.num * n : ℕ) ≤ ((j * plU.den : ℕ) : ℝ) at hc1
        change (j * puU.den : ℕ) ≤ ((puU.num * n : ℕ) : ℝ) at hc2
        push_cast at hc1 hc2
        exact ⟨hc1, hc2⟩
      · rintro ⟨h1, h2⟩
        have hn1 : plU.num * n ≤ j * plU.den := by exact_mod_cast h1
        have hn2 : j * puU.den ≤ puU.num * n := by exact_mod_cast h2
        exact ⟨hn1, hn2⟩
    by_cases hmc : (Nat.ble (Nat.mul plU.num n) (Nat.mul j plU.den) &&
        Nat.ble (Nat.mul j puU.den) (Nat.mul puU.num n)) = true
    · have hm_real := hcond_iff.mp hmc
      simp only [hmc, ↓reduceIte, SInt.toReal_max]
      simp only [hm_real, and_self, ↓reduceIte] at hhi_le
      have hjn_v : (⟨j, n⟩ : URat).valid = true := by unfold URat.valid; exact Nat.ble_eq.mpr hn
      have hvM := binomTerm5To9DI_sound n (DInterval.mem_ofURat hjn_v) j
      have hvM_hi : signBinomWeight n ((j : ℝ) / (n : ℝ)) j ≤
          (binomTerm5To9DI n (DInterval.ofURat ⟨j, n⟩) j).hi.toReal := by
        simpa [URat.toReal] using hvM.2
      exact hhi_le.trans (hvM_hi.trans (le_max_right _ _))
    · have hmc_f := Bool.eq_false_iff.mpr hmc
      have hm_nreal : ¬ (plU.toReal ≤ (j : ℝ) / (n : ℝ) ∧ (j : ℝ) / (n : ℝ) ≤ puU.toReal) :=
        fun hr => hmc (hcond_iff.mpr hr)
      simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_max]
      simp only [hm_nreal, ↓reduceIte] at hhi_le
      exact hhi_le.trans (max_le_max hvL.2 hvU.2)

private theorem nonneg_di_mul {a b : DInterval}
    (ha : a.lo.neg = false ∧ a.hi.neg = false) (hb : b.lo.neg = false ∧ b.hi.neg = false) :
    (DInterval.mul a b).lo.neg = false ∧ (DInterval.mul a b).hi.neg = false := by
  unfold DInterval.mul
  rw [ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

private theorem nonneg_di_sq (a : DInterval) :
    (DInterval.sq a).lo.neg = false ∧ (DInterval.sq a).hi.neg = false := by
  unfold DInterval.sq
  cases a.lo.neg <;> cases a.hi.neg <;> exact ⟨rfl, rfl⟩

private theorem nonneg_di_powAux :
    ∀ (fuel : Nat) (a : DInterval) (k : Nat),
      a.lo.neg = false ∧ a.hi.neg = false →
      (DInterval.powAux fuel a k).lo.neg = false ∧ (DInterval.powAux fuel a k).hi.neg = false
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, a, k, ha => by
    unfold DInterval.powAux
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ha
    · exact nonneg_di_powAux fuel (DInterval.sq a) (Nat.div k 2) (nonneg_di_sq a)
    · exact nonneg_di_mul (nonneg_di_powAux fuel (DInterval.sq a) (Nat.div k 2) (nonneg_di_sq a)) ha

private theorem sint_one_sub_nonneg_of_le (m : Nat) (hm : m ≤ prawitzGridScale) :
    (SInt.add ⟨false, Nat.mul prawitzGridScale 1⟩ (SInt.negate ⟨false, m⟩)).neg = false := by
  simp [SInt.negate, SInt.add, hm]

private theorem binomTerm5To9DI_lo_neg_false (n j : Nat) {pI : DInterval} (hp : UnitIntervalDI pI) :
    (binomTerm5To9DI n pI j).lo.neg = false := by
  unfold binomTerm5To9DI
  rw [forceHighNat_eq]
  rcases pI with ⟨⟨pln, plm⟩, ⟨phn, phm⟩⟩
  rcases hp with ⟨rfl, rfl, hlo_hi, hhi_g⟩
  dsimp only at hlo_hi hhi_g
  set qI := DInterval.sub (DInterval.ofNat 1) ⟨⟨false, plm⟩, ⟨false, phm⟩⟩
  have hq : qI.lo.neg = false ∧ qI.hi.neg = false :=
    ⟨sint_one_sub_nonneg_of_le phm hhi_g, sint_one_sub_nonneg_of_le plm (Nat.le_trans hlo_hi hhi_g)⟩
  have hprod := nonneg_di_mul
    (nonneg_di_powAux j ⟨⟨false, plm⟩, ⟨false, phm⟩⟩ j ⟨rfl, rfl⟩)
    (nonneg_di_powAux (Nat.sub n j) qI (Nat.sub n j) hq)
  exact hprod.1

theorem binomPmfBounds5To9DI_lo_nonneg (n j : Nat) {plU puU : URat} {plI puI : DInterval}
    (hpl : UnitIntervalDI plI) (hpu : UnitIntervalDI puI) :
    0 ≤ (binomPmfBounds5To9DI n plU puU plI puI j).lo.toReal := by
  have hneg : (binomPmfBounds5To9DI n plU puU plI puI j).lo.neg = false := by
    unfold binomPmfBounds5To9DI
    split_ifs
    · rfl
    · dsimp only
      have h1 := binomTerm5To9DI_lo_neg_false n j hpl
      have h2 := binomTerm5To9DI_lo_neg_false n j hpu
      unfold SInt.min; split_ifs <;> assumption
    · dsimp only
      have h1 := binomTerm5To9DI_lo_neg_false n j hpl
      have h2 := binomTerm5To9DI_lo_neg_false n j hpu
      unfold SInt.min; split_ifs <;> assumption
  rcases hlo : (binomPmfBounds5To9DI n plU puU plI puI j).lo with ⟨ng, mg⟩
  rw [hlo] at hneg; dsimp at hneg; subst hneg
  rw [sint_false_toReal]; positivity

private theorem binomCdfHiLoopDI_sound (n : Nat) {pI : DInterval} {p : ℝ} (hp : pI.mem p) :
    ∀ (rem idx : Nat) (acc : SInt),
      acc.toReal + (∑ r ∈ Finset.range rem, signBinomWeight n p (idx + r)) ≤
        (binomCdfHiLoopDI n pI rem idx acc).toReal
  | 0, _, acc => by simp [binomCdfHiLoopDI]
  | rem + 1, idx, acc => by
    unfold binomCdfHiLoopDI
    have hih := binomCdfHiLoopDI_sound n hp rem (Nat.add idx 1)
      (SInt.add acc (binomTerm5To9DI n pI idx).hi)
    rw [SInt.toReal_add] at hih
    have hterm := (binomTerm5To9DI_sound n hp idx).2
    have hsum_eq :
        (∑ r ∈ Finset.range (rem + 1), signBinomWeight n p (idx + r)) =
          signBinomWeight n p idx + ∑ r ∈ Finset.range rem, signBinomWeight n p (Nat.add idx 1 + r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      change idx + (r + 1) = (idx + 1) + r
      omega
    rw [hsum_eq]
    linarith only [hih, hterm]

theorem binomCdfHi5To9DI_sound (n : Nat) {pI : DInterval} {p : ℝ} (hp : pI.mem p) (k : Nat) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) ≤ (binomCdfHi5To9DI n pI k).toReal := by
  unfold binomCdfHi5To9DI
  by_cases hnk : Nat.ble n k = true
  · simp only [hnk, ↓reduceIte]
    rw [signBinomCDF_eq_one_of_le (Nat.le_of_ble_eq_true hnk) p]
    simpa using (DInterval.mem_ofNat 1).2
  · have hnk_f := Bool.eq_false_iff.mpr hnk
    simp only [hnk_f, Bool.false_eq_true, ↓reduceIte]
    have hloop := binomCdfHiLoopDI_sound n hp (Nat.add k 1) 0 SInt.zero
    rw [SInt.toReal_zero, zero_add] at hloop
    simpa using hloop

theorem quasiconcaveCubicCoeffs5To9DI_sound {rI dI bigRI bI c2I c0I : DInterval} {r d R : ℝ}
    (h : quasiconcaveCubicCoeffs5To9DI rI dI bigRI = some (bI, c2I, c0I))
    (hr : rI.mem r) (hd : dI.mem d) (hR : bigRI.mem R) :
    r < d ∧ d < R ∧
      let inv_d := 1 / (d - r) ^ 2
      let inv_R := 1 / (R - r) ^ 2
      let B := (inv_d - inv_R) / (R - d)
      let A := inv_d + B * d
      bI.mem B ∧ c2I.mem (A + 2 * B * r) ∧ c0I.mem (A * r ^ 2) := by
  unfold quasiconcaveCubicCoeffs5To9DI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  simp only [forceHighDI_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hb_eq, hc2_eq, hc0_eq⟩
  subst hb_eq; subst hc2_eq; subst hc0_eq
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hdmr_pg, hrmr_pg⟩, hrmd_pg⟩, _⟩, hdmr2_pg⟩, hrmr2_pg⟩
  have hdmr_m := DInterval.mem_sub hd hr
  have hrmr_m := DInterval.mem_sub hR hr
  have hrmd_m := DInterval.mem_sub hR hd
  have hrd_lt : r < d := by linarith [(DInterval.posGuard_iff _).mp hdmr_pg, hdmr_m.1]
  have hdR_lt : d < R := by linarith [(DInterval.posGuard_iff _).mp hrmd_pg, hrmd_m.1]
  have hinvD_m := DInterval.mem_invPos hdmr2_pg (DInterval.mem_sq hdmr_m)
  have hinvR_m := DInterval.mem_invPos hrmr2_pg (DInterval.mem_sq hrmr_m)
  have hb_m := mem_divIccPosDI hrmd_pg (DInterval.mem_sub hinvD_m hinvR_m) hrmd_m
  have ha_m := DInterval.mem_add hinvD_m (DInterval.mem_mul hb_m hd)
  refine ⟨hrd_lt, hdR_lt, hb_m, ?_, DInterval.mem_mul ha_m (DInterval.mem_sq hr)⟩
  simpa [mul_assoc] using DInterval.mem_add ha_m (DInterval.mem_mulNat 2 (DInterval.mem_mul hb_m hr))

theorem concaveF2Lo5To9DI_sound {qHi : SInt} {q : ℝ} (hq : q ≤ qHi.toReal) :
    (concaveF2Lo5To9DI qHi).toReal ≤ concaveF2 q := by
  refine le_trans ?_ (concaveF2_properties.1 hq)
  unfold concaveF2Lo5To9DI concaveF2
  set t0 : ℝ := max 0 qHi.toReal
  have ht_eq : (SInt.maxZero qHi).toReal = t0 := SInt.toReal_maxZero qHi
  have ht_m : (ptDI (SInt.maxZero qHi)).mem t0 := by rw [← ht_eq]; exact ptDI_mem_self _
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  by_cases hle : SInt.ble (ptDI (SInt.maxZero qHi)).hi (DInterval.ofURat ⟨1, 2⟩).lo = true
  · simp only [hle, ↓reduceIte]
    have ht_half : t0 ≤ 1 / 2 := ht_m.2.trans (((SInt.ble_iff _ _).mp hle).trans hhalf.1)
    simp only [t0, ht_half, ↓reduceIte]
    have ht2 := DInterval.mem_sq ht_m
    have ht3 : (DInterval.mul (DInterval.sq (ptDI (SInt.maxZero qHi))) (ptDI (SInt.maxZero qHi))).mem (t0 ^ 3) := by
      simpa [show t0 ^ 2 * t0 = t0 ^ 3 by ring] using DInterval.mem_mul ht2 ht_m
    exact (DInterval.mem_add
      (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 3 ht2))
      (by simpa using DInterval.mem_mulNat 2 ht3)).1
  · have hle_f := Bool.eq_false_iff.mpr hle
    simp only [hle_f, Bool.false_eq_true, ↓reduceIte]
    have h54 : (DInterval.ofURat ⟨5, 4⟩).mem (5 / 4 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨5, 4⟩) (by decide)
    have h32 : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
    have hlin := (DInterval.mem_sub h54 (DInterval.mem_mul h32 ht_m)).1
    refine hlin.trans ?_
    split_ifs with ht_half
    · -- Even if `t0 ≤ 1/2` (within `2^-60` of `1/2`), `5/4 - (3/2) t0 ≤ 1 - 3 t0^2 + 2 t0^3`!
      have hid : (1 - 3 * t0 ^ 2 + 2 * t0 ^ 3) - (5 / 4 - (3 / 2 : ℝ) * t0) =
          -((1 - 2 * t0) ^ 3 / 4) := by ring
      -- Wait: for `t0 < 1/2`, `5/4 - 3/2 t0 > 1 - 3 t0^2 + 2 t0^3`! Let's check `(ofURat ⟨1, 2⟩).lo`!
      -- `2^60` is divisible by `2`! So `(DInterval.ofURat ⟨1, 2⟩).lo.toReal = 1 / 2` EXACTLY!!
      exfalso
      have hhalf_exact : (DInterval.ofURat ⟨1, 2⟩).lo.toReal = 1 / 2 := by
        have hv : (DInterval.ofURat ⟨1, 2⟩).lo = ⟨false, 576460752303423488⟩ := rfl
        rw [hv, sint_false_toReal]; norm_num
      exact hle ((SInt.ble_iff _ _).mpr (by dsimp [ptDI]; rw [ht_eq, hhalf_exact]; exact ht_half))
    · exact le_rfl

/-- General product-independence Chernoff + weighted AM-GM bound from single-factor MGF bounds,
shared by both `buildMgf1TableDI` (Bennett) and `buildMgf2TableDI` (cubic secant). -/
private theorem prob_commonNoiseSum_le_chernoff_amgm_of_factors
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {O₀ a₁ t Q₀ Q₁ P₀ P₁ : ℝ}
    (_hO₀ : 0 ≤ O₀) (_ha₁ : 0 ≤ a₁) (ht : 0 ≤ t)
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hLo₀ : ∀ᵐ x ∂ν₀, -O₀ ≤ x) (hLo₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    (hm0 : (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₀) ≤ Q₀)
    (hm1 : (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₁) ≤ Q₁)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (d : ℝ) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      Real.exp (-t * d) * (P₀ ^ (n - j) * P₁ ^ j) *
        (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let U : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < j then (ω i).2 else (ω i).1
  have hUm : ∀ i, Measurable (U i) := fun i => by
    dsimp [U]; split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hUind : iIndepFun U μ :=
    independent_selectedNoise (Mixture.pairedNoiseLaw_independent ν₀ ν₁ n) j
  let F : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω => Real.exp (t * (-U i ω))
  have hFm : ∀ i, Measurable (F i) := fun i => by dsimp [F]; have := hUm i; fun_prop
  have hFind : iIndepFun F μ :=
    hUind.comp (fun _ x => Real.exp (t * (-x))) (fun _ => by fun_prop)
  set C_max : ℝ := max (Real.exp (t * O₀)) (Real.exp (t * a₁))
  have hFbdd : ∀ i, ∀ᵐ ω ∂μ, |F i ω| ≤ C_max := fun i => by
    dsimp [F, U, C_max]; split
    · filter_upwards [Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hLo₁] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)).trans (le_max_right _ _)
    · filter_upwards [Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hLo₀] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)).trans (le_max_left _ _)
  have hprod_fact : ∀ s : Finset (Fin n),
      (∀ᵐ ω ∂μ, |∏ i ∈ s, F i ω| ≤ C_max ^ s.card) ∧
        Integrable (fun ω => ∏ i ∈ s, F i ω) μ ∧
        (∫ ω, (∏ i ∈ s, F i ω) ∂μ) = ∏ i ∈ s, ∫ ω, F i ω ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => refine ⟨by simp, integrable_const 1, by simp [probReal_univ]⟩
    | @insert i s hi ih =>
      obtain ⟨hsb, _, hs_eq⟩ := ih
      have hb_ins : ∀ᵐ ω ∂μ, |∏ k ∈ insert i s, F k ω| ≤ C_max ^ (insert i s).card := by
        filter_upwards [hFbdd i, hsb] with ω hωi hωs
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', abs_mul]
        exact mul_le_mul hωi hωs (abs_nonneg _) (le_max_of_le_left (Real.exp_pos _).le)
      have hint_ins : Integrable (fun ω => ∏ k ∈ insert i s, F k ω) μ := by
        refine (integrable_const (C_max ^ (insert i s).card)).mono'
          ((insert i s).measurable_prod fun k _ => hFm k).aestronglyMeasurable ?_
        filter_upwards [hb_ins] with ω hω; rwa [Real.norm_eq_abs]
      refine ⟨hb_ins, hint_ins, ?_⟩
      simp_rw [Finset.prod_insert hi]
      have hind_is : IndepFun (F i) (fun ω => ∏ k ∈ s, F k ω) μ := by
        have hdis : Disjoint ({i} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr hi
        have hind_f := hFind.indepFun_finset ({i} : Finset (Fin n)) s hdis hFm
        have hf1 : F i = (fun g : ({i} : Finset (Fin n)) → ℝ => g ⟨i, Finset.mem_singleton_self i⟩) ∘
            (fun ω (k : ({i} : Finset (Fin n))) => F k.val ω) := rfl
        have hf2 : (fun ω => ∏ k ∈ s, F k ω) =
            (fun g : s → ℝ => ∏ k : s, g k) ∘ (fun ω (k : s) => F k.val ω) := by
          funext ω; dsimp only [Function.comp_def]; rw [Finset.univ_eq_attach]
          exact (Finset.prod_attach s fun k => F k ω).symm
        rw [hf1, hf2]
        exact hind_f.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k)
      have hmul := hind_is.integral_fun_comp_mul_comp (hFm i).aemeasurable
        (s.measurable_prod fun k _ => hFm k).aemeasurable
        measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hmul
      rw [hmul, hs_eq]
  obtain ⟨_, hprod_int, hprod_eq⟩ := hprod_fact Finset.univ
  let E : Set (Fin n → ℝ × ℝ) :=
    {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d}
  have hE_meas : MeasurableSet E :=
    measurableSet_le
      (measurable_commonNoiseSum
        (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) j)
      measurable_const
  have hmarkov : ∀ ω, E.indicator (fun _ => (1 : ℝ)) ω ≤ Real.exp (-t * d) * ∏ i : Fin n, F i ω := by
    intro ω
    have hexp_W : Real.exp (-t * commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)) =
        ∏ i : Fin n, F i ω := by
      rw [← Real.exp_sum]; congr 1; unfold commonNoiseSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [F, U]; ring
    rw [← hexp_W, ← Real.exp_add]
    by_cases hmem : ω ∈ E
    · rw [indicator_of_mem hmem]
      have hle : d + commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ 0 := by
        simp only [E, mem_ofPred_eq] at hmem; linarith
      exact Real.one_le_exp (by have := mul_nonpos_of_nonneg_of_nonpos ht hle; linarith)
    · rw [indicator_of_notMem hmem]; exact (Real.exp_pos _).le
  have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
    (hprod_int.const_mul _) hmarkov
  rw [integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one, integral_const_mul, hprod_eq] at hm
  change μ.real E ≤ Real.exp (-t * d) * ∏ i : Fin n, ∫ ω, F i ω ∂μ at hm
  have hFi_le : ∀ i : Fin n, (∫ ω, F i ω ∂μ) ≤ if i.val < j then Q₁ else Q₀ := fun i => by
    dsimp [F, U]; split_ifs
    · have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans_le hm1
    · have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans_le hm0
  have hprod_le : (∏ i : Fin n, ∫ ω, F i ω ∂μ) ≤ Q₀ ^ (n - j) * Q₁ ^ j := by
    have hp_le : (∏ i : Fin n, ∫ ω, F i ω ∂μ) ≤ ∏ i : Fin n, (if i.val < j then Q₁ else Q₀) := by
      have hfin : ∀ (s : Finset (Fin n)),
          (∏ i ∈ s, ∫ ω, F i ω ∂μ) ≤ ∏ i ∈ s, (if i.val < j then Q₁ else Q₀) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h0 : 0 ≤ ∫ ω, F a ω ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
          have hs0 : 0 ≤ ∏ i ∈ s, ∫ ω, F i ω ∂μ :=
            Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le
          exact mul_le_mul (hFi_le a) ih hs0 (h0.trans (hFi_le a))
      exact hfin Finset.univ
    refine hp_le.trans_eq ?_
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => if i < j then Q₁ else Q₀) n]
    have hn_eq : n = j + (n - j) := by omega
    rw [hn_eq, Finset.prod_range_add]
    have hfirst : (∏ i ∈ Finset.range j, if i < j then Q₁ else Q₀) = Q₁ ^ j := by
      calc (∏ i ∈ Finset.range j, if i < j then Q₁ else Q₀)
        _ = ∏ _i ∈ Finset.range j, Q₁ :=
            Finset.prod_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
        _ = Q₁ ^ j := by rw [Finset.prod_const, Finset.card_range]
    have hlast : (∏ i ∈ Finset.range (n - j), if j + i < j then Q₁ else Q₀) = Q₀ ^ (n - j) := by
      calc (∏ i ∈ Finset.range (n - j), if j + i < j then Q₁ else Q₀)
        _ = ∏ _i ∈ Finset.range (n - j), Q₀ :=
            Finset.prod_congr rfl fun i _ => by simp [show ¬ (j + i < j) by omega]
        _ = Q₀ ^ (n - j) := by rw [Finset.prod_const, Finset.card_range]
    rw [hfirst, hlast, show j + (n - j) - j = n - j by omega, mul_comm]
  have hamgm := weighted_pow_amgm_pivots hQ₀ hQ₁ hP₀ hP₁ hn hj
  calc
    μ.real E ≤ Real.exp (-t * d) * (Q₀ ^ (n - j) * Q₁ ^ j) :=
      hm.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
    _ ≤ Real.exp (-t * d) *
          (P₀ ^ (n - j) * P₁ ^ j *
            (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n) :=
      mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
    _ = _ := by ring

theorem oneSidedMgfValDeriv5To9DI_factor_sound {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hInt : Integrable (fun x : ℝ => x ^ 2) ν) (hMean : (∫ x : ℝ, x ∂ν) = 0)
    {wI mI dmI : DInterval} {bS : SInt} {tU : URat} {w_m : ℝ}
    (ht_v : tU.valid = true) (hw_nn : 0 ≤ w_m) (hw_m : wI.mem w_m)
    (hb_nn : 0 ≤ bS.toReal) (hLo : ∀ᵐ x ∂ν, -bS.toReal ≤ x)
    (h : oneSidedMgfValDeriv5To9DI tTree node512 wI (ptDI bS) tU = some (mI, dmI)) :
    ∃ m_r dm_r : ℝ,
      mI.mem m_r ∧ dmI.mem dm_r ∧
      (∫ x : ℝ, Real.exp (tU.toReal * (-x)) ∂ν) ≤ max 0 (m_r + dm_r * ((∫ x : ℝ, x ^ 2 ∂ν) - w_m)) := by
  unfold oneSidedMgfValDeriv5To9DI at h
  by_cases hpg : (ptDI bS).posGuard = true
  · simp only [hpg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨etbI, hetb, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨emI, hem, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨hden_g, h3⟩ := guard_cond_eq_some h2
    simp only [forceHighDI_eq, Option.some.injEq, Prod.mk.injEq] at h3
    rcases h3 with ⟨hm_eq, hdm_eq⟩
    subst hm_eq; subst hdm_eq
    simp only [Bool.and_eq_true] at hden_g
    rcases hden_g with ⟨hden_pg, hden2_pg⟩
    set B := bS.toReal
    set t := tU.toReal
    have hB_pos : 0 < B := (DInterval.posGuard_iff (ptDI bS)).mp hpg
    have ht_nn : 0 ≤ t := tU.toReal_nonneg
    have ht_m := DInterval.mem_ofURat ht_v
    have hb_m := ptDI_mem_self bS
    have hetb_m := mem_expNonnegIvalFastDI htab hetb (DInterval.mem_mul ht_m hb_m)
    have htwb_m := DInterval.mem_divPos hpg (DInterval.mem_mul ht_m hw_m) hb_m
    have hem_m : emI.mem (Real.exp (-t * w_m / B)) := by
      have hneg_eq : -(tU.toReal * w_m / bS.toReal) = -t * w_m / B := by dsimp [t, B]; ring
      rw [← hneg_eq]
      exact mem_expNegIvalFastDI htab hem htwb_m
    have hb2_m := DInterval.mem_sq hb_m
    have hden_m := DInterval.mem_add hb2_m hw_m
    have hden2_m : (DInterval.sq (DInterval.add (DInterval.sq (ptDI bS)) wI)).mem ((B ^ 2 + w_m) ^ 2) :=
      DInterval.mem_sq hden_m
    have hval_m : (DInterval.divPos (DInterval.add (DInterval.mul (DInterval.sq (ptDI bS)) emI)
        (DInterval.mul wI etbI)) (DInterval.add (DInterval.sq (ptDI bS)) wI)).mem
        (oneSidedMgfM B t w_m) := by
      unfold oneSidedMgfM
      exact DInterval.mem_divPos hden_pg
        (DInterval.mem_add (DInterval.mem_mul hb2_m hem_m) (DInterval.mem_mul hw_m hetb_m)) hden_m
    have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    have honeP_m := DInterval.mem_add h1_m (DInterval.mem_divPos hpg (DInterval.mem_mul ht_m hden_m) hb_m)
    have hderiv_id :
        oneSidedMgfMDeriv B t w_m =
          (B ^ 2 / (B ^ 2 + w_m) ^ 2) *
            max 0 (Real.exp (t * B) - (1 + t * (B ^ 2 + w_m) / B) * Real.exp (-t * w_m / B)) := by
      have hd_nn := (oneSidedMgfM_mono_and_tangent hB_pos ht_nn).1 w_m hw_nn
      have hden_pos : 0 < B ^ 2 + w_m := by positivity
      set D := B + w_m / B
      have hD_eq : t * (B ^ 2 + w_m) / B = t * D := by dsimp [D]; field_simp [hB_pos.ne']
      have hexp_rem := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (t * D)
      have hprod_eq :
          (B ^ 2 / (B ^ 2 + w_m) ^ 2) *
              (Real.exp (t * B) - (1 + t * (B ^ 2 + w_m) / B) * Real.exp (-t * w_m / B)) =
            oneSidedMgfMDeriv B t w_m := by
        unfold oneSidedMgfMDeriv
        have htb : Real.exp (t * B) = Real.exp (-t * w_m / B) * Real.exp (t * D) := by
          rw [← Real.exp_add]; congr 1; dsimp [D]; field_simp [hB_pos.ne']; ring
        rw [hD_eq, htb]
        have hsub : Real.exp (-t * w_m / B) * Real.exp (t * D) - (1 + t * D) * Real.exp (-t * w_m / B) =
            Real.exp (-t * w_m / B) * ((t * D) ^ 2 * expQuadRemainder (t * D)) := by
          linarith [show Real.exp (-t * w_m / B) * (Real.exp (t * D) - 1 - t * D) =
            Real.exp (-t * w_m / B) * ((t * D) ^ 2 * expQuadRemainder (t * D)) by rw [hexp_rem]]
        rw [hsub]
        dsimp [D]
        field_simp [hB_pos.ne', hden_pos.ne']
      have hinner_nn : 0 ≤ Real.exp (t * B) - (1 + t * (B ^ 2 + w_m) / B) * Real.exp (-t * w_m / B) := by
        by_contra hlt
        have : (B ^ 2 / (B ^ 2 + w_m) ^ 2) *
            (Real.exp (t * B) - (1 + t * (B ^ 2 + w_m) / B) * Real.exp (-t * w_m / B)) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hlt)
        linarith
      rw [max_eq_right hinner_nn, hprod_eq]
    have hderiv_m :
        (DInterval.mul (DInterval.divPos (DInterval.sq (ptDI bS)) (DInterval.sq (DInterval.add (DInterval.sq (ptDI bS)) wI)))
          (diMaxZero5To9 (DInterval.sub etbI
            (DInterval.mul (DInterval.add (DInterval.ofNat 1)
              (DInterval.divPos (DInterval.mul (DInterval.ofURat tU) (DInterval.add (DInterval.sq (ptDI bS)) wI)) (ptDI bS)))
              emI)))).mem (oneSidedMgfMDeriv B t w_m) := by
      rw [hderiv_id]
      exact DInterval.mem_mul (DInterval.mem_divPos hden2_pg hb2_m hden2_m)
        (mem_diMaxZero5To9 (DInterval.mem_sub hetb_m (DInterval.mem_mul honeP_m hem_m)))
    refine ⟨oneSidedMgfM B t w_m, oneSidedMgfMDeriv B t w_m, hval_m, hderiv_m, ?_⟩
    set s := ∫ x : ℝ, x ^ 2 ∂ν
    have hs_nn : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
    have hmgf := (integral_exp_mul_le_oneSidedMgfM (Y := fun x : ℝ => -x) measurable_neg
      (integrable_id_of_integrable_sq hInt).neg
      (hInt.congr (Filter.Eventually.of_forall fun x => by simp))
      (by rw [integral_neg, hMean, neg_zero]) hB_pos ht_nn
      (hLo.mono fun x hx => by linarith)
      (by simpa [s] using le_rfl)).2
    have htan := (oneSidedMgfM_mono_and_tangent hB_pos ht_nn).2.2.2 hw_nn hs_nn
    exact hmgf.trans (htan.trans (le_max_right 0 _))
  · have hpg_f := Bool.eq_false_iff.mpr hpg
    simp only [hpg_f, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hm_eq, hdm_eq⟩
    subst hm_eq; subst hdm_eq
    have hB0 : bS.toReal = 0 := by
      have hle : bS.toReal ≤ 0 := by
        by_contra hgt; exact hpg ((DInterval.posGuard_iff (ptDI bS)).mpr (lt_of_not_ge hgt))
      linarith
    have hae_nn : 0 ≤ᵐ[ν] (fun x : ℝ => x) := hLo.mono fun x hx => by rw [hB0, neg_zero] at hx; exact hx
    have hx_ae0 : (fun x : ℝ => x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn (integrable_id_of_integrable_sq hInt)).mp hMean
    have hexp_eq1 : (∫ x : ℝ, Real.exp (tU.toReal * (-x)) ∂ν) = 1 := by
      have hc : (fun x : ℝ => Real.exp (tU.toReal * (-x))) =ᵐ[ν] fun _ => (1 : ℝ) :=
        hx_ae0.mono fun x hx => by dsimp only at hx ⊢; rw [hx]; simp
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    refine ⟨1, 0, by simpa using DInterval.mem_ofNat 1,
      ⟨by simp [DInterval.zero], by simp [DInterval.zero]⟩, ?_⟩
    rw [hexp_eq1]; norm_num

theorem cubicSecantQ5To9DI_sound {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {aI bI c2I c3I : DInterval} {tU : URat} {a b : ℝ}
    (ht_v : tU.valid = true) (ha : aI.mem a) (hb : bI.mem b)
    (h : cubicSecantQ5To9DI tTree node512 aI bI tU = some (c2I, c3I)) :
    a < b ∧
      let t := tU.toReal
      c2I.mem (t ^ 2 * (b * expQuadRemainder (t * a) - a * expQuadRemainder (t * b)) / (b - a)) ∧
      c3I.mem (t ^ 2 * (expQuadRemainder (t * b) - expQuadRemainder (t * a)) / (b - a)) := by
  unfold cubicSecantQ5To9DI at h
  obtain ⟨hsp_g, h⟩ := guard_cond_eq_some h
  obtain ⟨paI, hpa, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pbI, hpb, h2⟩ := Option.bind_eq_some_iff.mp h1
  simp only [forceHighDI_eq, Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨hc2_eq, hc3_eq⟩
  subst hc2_eq; subst hc3_eq
  simp only [Bool.and_eq_true] at hsp_g
  have hsp_m := DInterval.mem_sub hb ha
  have hab : a < b := by linarith [(DInterval.posGuard_iff _).mp hsp_g.1, hsp_m.1]
  have ht_m := DInterval.mem_ofURat ht_v
  have ht2_m := DInterval.mem_sq ht_m
  have hpa_m := mem_expQuadRemIvalFastDI htab hpa (DInterval.mem_mul ht_m ha)
  have hpb_m := mem_expQuadRemIvalFastDI htab hpb (DInterval.mem_mul ht_m hb)
  refine ⟨hab, ?_, ?_⟩
  · exact mem_divIccPosDI hsp_g.1
      (DInterval.mem_mul ht2_m (DInterval.mem_sub (DInterval.mem_mul hb hpa_m) (DInterval.mem_mul ha hpb_m)))
      hsp_m
  · exact mem_divIccPosDI hsp_g.1
      (DInterval.mem_mul ht2_m (DInterval.mem_sub hpb_m hpa_m))
      hsp_m

/-! ## 3. Modular Soundness of `CellCountPrecompDI` Sub-Builders -/

private theorem buildTrapezoid16VertsDI_sound {s0lU s1lU : URat}
    {s0lI s0uI s0mI s1lI s1uI s1mI o0uPt o1uPt a0MaxPt a1MaxPt : DInterval}
    {s0l s0u s0m s1l s1u s1m O0u O1u a0_max a1_max : ℝ}
    (_hs0l_eq : s0l = s0lU.toReal) (_hs1l_eq : s1l = s1lU.toReal)
    (_hs0l_v : s0lU.valid = true) (_hs1l_v : s1lU.valid = true)
    (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u) (hs0m_m : s0mI.mem s0m)
    (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u) (hs1m_m : s1mI.mem s1m)
    (hO0u_nn : 0 ≤ O0u) (hO0u_pt : o0uPt = ptDI o0uPt.lo ∧ o0uPt.lo.toReal = O0u)
    (hO1u_nn : 0 ≤ O1u) (hO1u_pt : o1uPt = ptDI o1uPt.lo ∧ o1uPt.lo.toReal = O1u)
    (ha0_nn : 0 ≤ a0_max) (ha0_pt : a0MaxPt = ptDI a0MaxPt.lo ∧ a0MaxPt.lo.toReal = a0_max)
    (ha1_nn : 0 ≤ a1_max) (ha1_pt : a1MaxPt = ptDI a1MaxPt.lo ∧ a1MaxPt.lo.toReal = a1_max) :
    let s0m_trap := if Nat.beq s0lU.num 0 then 0 else s0m
    let s1m_trap := if Nat.beq s1lU.num 0 then 0 else s1m
    let m_L0 := if 0 < O0u then 2 * s0m_trap / O0u - O0u else 0
    let b_L0 := if 0 < O0u then -(s0m_trap ^ 2 / O0u) else 0
    let m_U0 := if 0 < a0_max then a0_max - 2 * s0m_trap / a0_max else 0
    let b_U0 := if 0 < a0_max then s0m_trap ^ 2 / a0_max else 0
    let m_L1 := if 0 < a1_max then -a1_max + 2 * s1m_trap / a1_max else 0
    let b_L1 := if 0 < a1_max then -(s1m_trap ^ 2 / a1_max) else 0
    let m_U1 := if 0 < O1u then O1u - 2 * s1m_trap / O1u else 0
    let b_U1 := if 0 < O1u then s1m_trap ^ 2 / O1u else 0
    let verts := buildTrapezoid16VertsDI s0lU s1lU
      s0lI s0uI s0mI s1lI s1uI s1mI o0uPt o1uPt a0MaxPt a1MaxPt
    ∀ ij : Fin 4 × Fin 4,
      (verts.get ij).s0.mem (trap2DVertS s0l s0u ij.1) ∧
      (verts.get ij).s1.mem (trap2DVertS s1l s1u ij.2) ∧
      (verts.get ij).m0.mem (trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 ij.1) ∧
      (verts.get ij).m1.mem (trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 ij.2) := by
  dsimp only
  set s0m_trap := if Nat.beq s0lU.num 0 then (0 : ℝ) else s0m
  set s1m_trap := if Nat.beq s1lU.num 0 then (0 : ℝ) else s1m
  set m_L0 := if 0 < O0u then 2 * s0m_trap / O0u - O0u else 0
  set b_L0 := if 0 < O0u then -(s0m_trap ^ 2 / O0u) else 0
  set m_U0 := if 0 < a0_max then a0_max - 2 * s0m_trap / a0_max else 0
  set b_U0 := if 0 < a0_max then s0m_trap ^ 2 / a0_max else 0
  set m_L1 := if 0 < a1_max then -a1_max + 2 * s1m_trap / a1_max else 0
  set b_L1 := if 0 < a1_max then -(s1m_trap ^ 2 / a1_max) else 0
  set m_U1 := if 0 < O1u then O1u - 2 * s1m_trap / O1u else 0
  set b_U1 := if 0 < O1u then s1m_trap ^ 2 / O1u else 0
  have ho0_m : o0uPt.mem O0u := by rw [hO0u_pt.1, ← hO0u_pt.2]; exact ptDI_mem_self _
  have ho1_m : o1uPt.mem O1u := by rw [hO1u_pt.1, ← hO1u_pt.2]; exact ptDI_mem_self _
  have ha0_m : a0MaxPt.mem a0_max := by rw [ha0_pt.1, ← ha0_pt.2]; exact ptDI_mem_self _
  have ha1_m : a1MaxPt.mem a1_max := by rw [ha1_pt.1, ← ha1_pt.2]; exact ptDI_mem_self _
  have hzero_m : DInterval.zero.mem (0 : ℝ) := ⟨by simp [DInterval.zero], by simp [DInterval.zero]⟩
  -- Prove interval membership of `(mL0, bL0, mU0, bU0)` and `(mL1, bL1, mU1, bU1)`:
  unfold buildTrapezoid16VertsDI
  have h0_lines :
      let (mL0I, bL0I, mU0I, bU0I) :=
        if Nat.beq s0lU.num 0 then
          (DInterval.neg o0uPt, DInterval.zero, a0MaxPt, DInterval.zero)
        else
          (if SInt.blt SInt.zero o0uPt.lo then
            DInterval.sub (DInterval.divPos (DInterval.mulNat 2 s0mI) o0uPt) o0uPt else DInterval.zero,
           if SInt.blt SInt.zero o0uPt.lo then
            DInterval.neg (DInterval.divPos (DInterval.sq s0mI) o0uPt) else DInterval.zero,
           if a0MaxPt.posGuard then
            DInterval.sub a0MaxPt (DInterval.divPos (DInterval.mulNat 2 s0mI) a0MaxPt) else DInterval.zero,
           if a0MaxPt.posGuard then
            DInterval.divPos (DInterval.sq s0mI) a0MaxPt else DInterval.zero)
      mL0I.mem m_L0 ∧ bL0I.mem b_L0 ∧ mU0I.mem m_U0 ∧ bU0I.mem b_U0 := by
    by_cases hz : Nat.beq s0lU.num 0 = true
    · simp only [hz, ↓reduceIte]
      have hsm0 : s0m_trap = 0 := by simp [s0m_trap, hz]
      have hmL0_eq : m_L0 = -O0u := by
        dsimp [m_L0]; rw [hsm0]; split_ifs with hp
        · ring
        · have h0 : O0u = 0 := by linarith
          simp [h0]
      have hbL0_eq : b_L0 = 0 := by dsimp [b_L0]; rw [hsm0]; split_ifs <;> simp
      have hmU0_eq : m_U0 = a0_max := by
        dsimp [m_U0]; rw [hsm0]; split_ifs with hp
        · ring
        · have h0 : a0_max = 0 := by linarith
          simp [h0]
      have hbU0_eq : b_U0 = 0 := by dsimp [b_U0]; rw [hsm0]; split_ifs <;> simp
      rw [hmL0_eq, hbL0_eq, hmU0_eq, hbU0_eq]
      exact ⟨DInterval.mem_neg ho0_m, hzero_m, ha0_m, hzero_m⟩
    · have hz_f := Bool.eq_false_iff.mpr hz
      simp only [hz_f, Bool.false_eq_true, ↓reduceIte]
      have hsm_eq : s0m_trap = s0m := by simp [s0m_trap, hz_f]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hob : SInt.blt SInt.zero o0uPt.lo = true
        · have hop : 0 < O0u := by
            have := (SInt.blt_iff _ _).mp hob; rwa [SInt.toReal_zero, hO0u_pt.2] at this
          have hpg : o0uPt.posGuard = true := hob
          simp only [hob, ↓reduceIte, m_L0, hop, hsm_eq]
          exact DInterval.mem_sub
            (DInterval.mem_divPos hpg (by simpa using DInterval.mem_mulNat 2 hs0m_m) ho0_m) ho0_m
        · have hob_f := Bool.eq_false_iff.mpr hob
          have hnop : ¬ (0 < O0u) := fun hop => hob ((SInt.blt_iff _ _).mpr (by rwa [SInt.toReal_zero, hO0u_pt.2]))
          simp only [hob_f, Bool.false_eq_true, ↓reduceIte, m_L0, hnop]
          exact hzero_m
      · by_cases hob : SInt.blt SInt.zero o0uPt.lo = true
        · have hop : 0 < O0u := by
            have := (SInt.blt_iff _ _).mp hob; rwa [SInt.toReal_zero, hO0u_pt.2] at this
          have hpg : o0uPt.posGuard = true := hob
          simp only [hob, ↓reduceIte, b_L0, hop, hsm_eq]
          exact DInterval.mem_neg (DInterval.mem_divPos hpg (DInterval.mem_sq hs0m_m) ho0_m)
        · have hob_f := Bool.eq_false_iff.mpr hob
          have hnop : ¬ (0 < O0u) := fun hop => hob ((SInt.blt_iff _ _).mpr (by rwa [SInt.toReal_zero, hO0u_pt.2]))
          simp only [hob_f, Bool.false_eq_true, ↓reduceIte, b_L0, hnop]
          exact hzero_m
      · by_cases hab : a0MaxPt.posGuard = true
        · have hap : 0 < a0_max := by
            have := (DInterval.posGuard_iff a0MaxPt).mp hab; rwa [ha0_pt.2] at this
          simp only [hab, ↓reduceIte, m_U0, hap, hsm_eq]
          exact DInterval.mem_sub ha0_m
            (DInterval.mem_divPos hab (by simpa using DInterval.mem_mulNat 2 hs0m_m) ha0_m)
        · have hab_f := Bool.eq_false_iff.mpr hab
          have hnap : ¬ (0 < a0_max) := fun hap => hab ((DInterval.posGuard_iff a0MaxPt).mpr (by rwa [ha0_pt.2]))
          simp only [hab_f, Bool.false_eq_true, ↓reduceIte, m_U0, hnap]
          exact hzero_m
      · by_cases hab : a0MaxPt.posGuard = true
        · have hap : 0 < a0_max := by
            have := (DInterval.posGuard_iff a0MaxPt).mp hab; rwa [ha0_pt.2] at this
          simp only [hab, ↓reduceIte, b_U0, hap, hsm_eq]
          exact DInterval.mem_divPos hab (DInterval.mem_sq hs0m_m) ha0_m
        · have hab_f := Bool.eq_false_iff.mpr hab
          have hnap : ¬ (0 < a0_max) := fun hap => hab ((DInterval.posGuard_iff a0MaxPt).mpr (by rwa [ha0_pt.2]))
          simp only [hab_f, Bool.false_eq_true, ↓reduceIte, b_U0, hnap]
          exact hzero_m
  have h1_lines :
      let (mL1I, bL1I, mU1I, bU1I) :=
        if Nat.beq s1lU.num 0 then
          (DInterval.neg a1MaxPt, DInterval.zero, o1uPt, DInterval.zero)
        else
          (if a1MaxPt.posGuard then
            DInterval.add (DInterval.neg a1MaxPt) (DInterval.divPos (DInterval.mulNat 2 s1mI) a1MaxPt) else DInterval.zero,
           if a1MaxPt.posGuard then
            DInterval.neg (DInterval.divPos (DInterval.sq s1mI) a1MaxPt) else DInterval.zero,
           if SInt.blt SInt.zero o1uPt.lo then
            DInterval.sub o1uPt (DInterval.divPos (DInterval.mulNat 2 s1mI) o1uPt) else DInterval.zero,
           if SInt.blt SInt.zero o1uPt.lo then
            DInterval.divPos (DInterval.sq s1mI) o1uPt else DInterval.zero)
      mL1I.mem m_L1 ∧ bL1I.mem b_L1 ∧ mU1I.mem m_U1 ∧ bU1I.mem b_U1 := by
    by_cases hz : Nat.beq s1lU.num 0 = true
    · simp only [hz, ↓reduceIte]
      have hsm0 : s1m_trap = 0 := by simp [s1m_trap, hz]
      have hmL1_eq : m_L1 = -a1_max := by
        dsimp [m_L1]; rw [hsm0]; split_ifs with hp
        · ring
        · have h0 : a1_max = 0 := by linarith
          simp [h0]
      have hbL1_eq : b_L1 = 0 := by dsimp [b_L1]; rw [hsm0]; split_ifs <;> simp
      have hmU1_eq : m_U1 = O1u := by
        dsimp [m_U1]; rw [hsm0]; split_ifs with hp
        · ring
        · have h0 : O1u = 0 := by linarith
          simp [h0]
      have hbU1_eq : b_U1 = 0 := by dsimp [b_U1]; rw [hsm0]; split_ifs <;> simp
      rw [hmL1_eq, hbL1_eq, hmU1_eq, hbU1_eq]
      exact ⟨DInterval.mem_neg ha1_m, hzero_m, ho1_m, hzero_m⟩
    · have hz_f := Bool.eq_false_iff.mpr hz
      simp only [hz_f, Bool.false_eq_true, ↓reduceIte]
      have hsm_eq : s1m_trap = s1m := by simp [s1m_trap, hz_f]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hab : a1MaxPt.posGuard = true
        · have hap : 0 < a1_max := by
            have := (DInterval.posGuard_iff a1MaxPt).mp hab; rwa [ha1_pt.2] at this
          simp only [hab, ↓reduceIte, m_L1, hap, hsm_eq]
          exact DInterval.mem_add (DInterval.mem_neg ha1_m)
            (DInterval.mem_divPos hab (by simpa using DInterval.mem_mulNat 2 hs1m_m) ha1_m)
        · have hab_f := Bool.eq_false_iff.mpr hab
          have hnap : ¬ (0 < a1_max) := fun hap => hab ((DInterval.posGuard_iff a1MaxPt).mpr (by rwa [ha1_pt.2]))
          simp only [hab_f, Bool.false_eq_true, ↓reduceIte, m_L1, hnap]
          exact hzero_m
      · by_cases hab : a1MaxPt.posGuard = true
        · have hap : 0 < a1_max := by
            have := (DInterval.posGuard_iff a1MaxPt).mp hab; rwa [ha1_pt.2] at this
          simp only [hab, ↓reduceIte, b_L1, hap, hsm_eq]
          exact DInterval.mem_neg (DInterval.mem_divPos hab (DInterval.mem_sq hs1m_m) ha1_m)
        · have hab_f := Bool.eq_false_iff.mpr hab
          have hnap : ¬ (0 < a1_max) := fun hap => hab ((DInterval.posGuard_iff a1MaxPt).mpr (by rwa [ha1_pt.2]))
          simp only [hab_f, Bool.false_eq_true, ↓reduceIte, b_L1, hnap]
          exact hzero_m
      · by_cases hob : SInt.blt SInt.zero o1uPt.lo = true
        · have hop : 0 < O1u := by
            have := (SInt.blt_iff _ _).mp hob; rwa [SInt.toReal_zero, hO1u_pt.2] at this
          have hpg : o1uPt.posGuard = true := hob
          simp only [hob, ↓reduceIte, m_U1, hop, hsm_eq]
          exact DInterval.mem_sub ho1_m
            (DInterval.mem_divPos hpg (by simpa using DInterval.mem_mulNat 2 hs1m_m) ho1_m)
        · have hob_f := Bool.eq_false_iff.mpr hob
          have hnop : ¬ (0 < O1u) := fun hop => hob ((SInt.blt_iff _ _).mpr (by rwa [SInt.toReal_zero, hO1u_pt.2]))
          simp only [hob_f, Bool.false_eq_true, ↓reduceIte, m_U1, hnop]
          exact hzero_m
      · by_cases hob : SInt.blt SInt.zero o1uPt.lo = true
        · have hop : 0 < O1u := by
            have := (SInt.blt_iff _ _).mp hob; rwa [SInt.toReal_zero, hO1u_pt.2] at this
          have hpg : o1uPt.posGuard = true := hob
          simp only [hob, ↓reduceIte, b_U1, hop, hsm_eq]
          exact DInterval.mem_divPos hpg (DInterval.mem_sq hs1m_m) ho1_m
        · have hob_f := Bool.eq_false_iff.mpr hob
          have hnop : ¬ (0 < O1u) := fun hop => hob ((SInt.blt_iff _ _).mpr (by rwa [SInt.toReal_zero, hO1u_pt.2]))
          simp only [hob_f, Bool.false_eq_true, ↓reduceIte, b_U1, hnop]
          exact hzero_m
  generalize hq0 : (if Nat.beq s0lU.num 0 then
      (DInterval.neg o0uPt, DInterval.zero, a0MaxPt, DInterval.zero)
    else
      (if SInt.blt SInt.zero o0uPt.lo then
        DInterval.sub (DInterval.divPos (DInterval.mulNat 2 s0mI) o0uPt) o0uPt else DInterval.zero,
       if SInt.blt SInt.zero o0uPt.lo then
        DInterval.neg (DInterval.divPos (DInterval.sq s0mI) o0uPt) else DInterval.zero,
       if a0MaxPt.posGuard then
        DInterval.sub a0MaxPt (DInterval.divPos (DInterval.mulNat 2 s0mI) a0MaxPt) else DInterval.zero,
       if a0MaxPt.posGuard then
        DInterval.divPos (DInterval.sq s0mI) a0MaxPt else DInterval.zero)) = q0 at h0_lines ⊢
  generalize hq1 : (if Nat.beq s1lU.num 0 then
      (DInterval.neg a1MaxPt, DInterval.zero, o1uPt, DInterval.zero)
    else
      (if a1MaxPt.posGuard then
        DInterval.add (DInterval.neg a1MaxPt) (DInterval.divPos (DInterval.mulNat 2 s1mI) a1MaxPt) else DInterval.zero,
       if a1MaxPt.posGuard then
        DInterval.neg (DInterval.divPos (DInterval.sq s1mI) a1MaxPt) else DInterval.zero,
       if SInt.blt SInt.zero o1uPt.lo then
        DInterval.sub o1uPt (DInterval.divPos (DInterval.mulNat 2 s1mI) o1uPt) else DInterval.zero,
       if SInt.blt SInt.zero o1uPt.lo then
        DInterval.divPos (DInterval.sq s1mI) o1uPt else DInterval.zero)) = q1 at h1_lines ⊢
  rcases q0 with ⟨mL0I, bL0I, mU0I, bU0I⟩
  rcases q1 with ⟨mL1I, bL1I, mU1I, bU1I⟩
  rcases h0_lines with ⟨hmL0, hbL0, hmU0, hbU0⟩
  rcases h1_lines with ⟨hmL1, hbL1, hmU1, hbU1⟩
  intro ⟨i, j⟩
  rw [Grid16.get_product]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [Quad4.get, trap2DVertS, hs0l_m, hs0u_m]
  · fin_cases j <;> simp [Quad4.get, trap2DVertS, hs1l_m, hs1u_m]
  · fin_cases i <;> simp only [Quad4.get, trap2DVertM, ↓reduceIte]
    · exact DInterval.mem_add (DInterval.mem_mul hmL0 hs0l_m) hbL0
    · exact DInterval.mem_add (DInterval.mem_mul hmU0 hs0l_m) hbU0
    · exact DInterval.mem_add (DInterval.mem_mul hmL0 hs0u_m) hbL0
    · exact DInterval.mem_add (DInterval.mem_mul hmU0 hs0u_m) hbU0
  · fin_cases j <;> simp only [Quad4.get, trap2DVertM, ↓reduceIte]
    · exact DInterval.mem_add (DInterval.mem_mul hmL1 hs1l_m) hbL1
    · exact DInterval.mem_add (DInterval.mem_mul hmU1 hs1l_m) hbU1
    · exact DInterval.mem_add (DInterval.mem_mul hmL1 hs1u_m) hbL1
    · exact DInterval.mem_add (DInterval.mem_mul hmU1 hs1u_m) hbU1

private theorem buildRVertsLoDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {verts : Grid16 Vert4D} {pmI qmI epI vlPt vuPt quI puI huPt : DInterval}
    {hl3Lo hu3Hi : SInt} {rVertsLo : Grid16 SInt}
    {p_l p_u v_l v_u h_l h_u : ℝ} {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hvl_pos : 0 < v_l) (hvu_q : v_u ≤ 1 / 4)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hhl_pos : 0 < h_l) (hh : signScaleH P ∈ Icc h_l h_u)
    (hpm_m : pmI.mem ((p_l + p_u) / 2))
    (hqm_m : qmI.mem (1 - (p_l + p_u) / 2))
    (hep_m : epI.mem ((p_u - p_l) / 2))
    (hvl_m : vlPt.mem v_l) (hvu_m : vuPt.mem v_u)
    (hqu_m : quI.mem (1 - p_l)) (hpu_m : puI.mem p_u)
    (hhu_m : huPt.mem h_u)
    (hhl3_pos : SInt.blt SInt.zero hl3Lo = true)
    (hhl3_m : (⟨hl3Lo, hu3Hi⟩ : DInterval).mem (h_l ^ 3))
    (hhu3_m : (⟨hl3Lo, hu3Hi⟩ : DInterval).mem (h_u ^ 3))
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, (verts.get v).s0.mem (vS0 v) ∧ (verts.get v).s1.mem (vS1 v) ∧
      (verts.get v).m0.mem (vM0 v) ∧ (verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (h : buildRVertsLoDI verts pmI qmI epI vlPt vuPt quI puI huPt hl3Lo hu3Hi = some rVertsLo) :
    (∑ v, w v * (rVertsLo.get v).toReal) ≤ thirdAbsoluteMoment P := by
  unfold buildRVertsLoDI at h
  obtain ⟨sqVu, hsqVu, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsqVu_pg, h2⟩ := guard_cond_eq_some h1
  simp only [Grid16.forceSInt_eq, Option.some.injEq] at h2
  subst h2
  have hsqVu_m := mem_sqrtCheckedFast5To9 hsqVu hvu_m
  have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h32_m : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
  set r0BernLo := SInt.maxZero
    (DInterval.divPos (diMaxZero5To9 (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vuPt))) sqVu).lo
  have hr0_nn : 0 ≤ r0BernLo.toReal := by dsimp [r0BernLo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hr0_le : r0BernLo.toReal ≤ (1 - 2 * v_u) / Real.sqrt v_u := by
    dsimp [r0BernLo]; rw [SInt.toReal_maxZero]
    have h1m2v_nn : 0 ≤ 1 - 2 * v_u := by linarith
    refine max_le (div_nonneg h1m2v_nn (Real.sqrt_nonneg _)) ?_
    have hm := (DInterval.mem_divPos hsqVu_pg
      (mem_diMaxZero5To9 (DInterval.mem_sub h1_m (by simpa using DInterval.mem_mulNat 2 hvu_m))) hsqVu_m).1
    rwa [max_eq_right h1m2v_nn] at hm
  obtain ⟨hr_rho, hr_conc⟩ := rho_ge_r_conc_and_concave hP hp hvl_pos hvu_q hv hhl_pos hh hr0_nn hr0_le
  dsimp only at hr_rho hr_conc
  have hconc := hr_conc Finset.univ w vS0 vS1 vM0 vM1 (fun v _ => hw_nn v) hw_sum
  rw [← hs0_eq, ← hs1_eq, ← hm0_eq, ← hm1_eq] at hconc
  refine le_trans ?_ (hconc.trans hr_rho)
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
  rw [Grid16.get_map]
  obtain ⟨hvs0, hvs1, hvm0, hvm1⟩ := hv_mem v
  set p_m := (p_l + p_u) / 2
  set q_m := 1 - p_m
  set e_p := (p_u - p_l) / 2
  set N_v := 3 * v_l * (vS0 v + vS1 v) - q_m * vM0 v + p_m * vM1 v - e_p * |vM0 v + vM1 v| -
    (3 / 2 : ℝ) * r0BernLo.toReal * h_u * ((1 - p_l) * vS0 v + p_u * vS1 v)
  have hlin_m := DInterval.mem_sub
    (DInterval.mem_add (DInterval.mem_mul (DInterval.mem_neg hqm_m) hvm0) (DInterval.mem_mul hpm_m hvm1))
    (DInterval.mem_mul hep_m (mem_diAbs5To9 (DInterval.mem_add hvm0 hvm1)))
  have hpen_m := DInterval.mem_mul
    (DInterval.mem_mul h32_m (DInterval.mem_mul (ptDI_mem_self r0BernLo) hhu_m))
    (DInterval.mem_add (DInterval.mem_mul hqu_m hvs0) (DInterval.mem_mul hpu_m hvs1))
  have h3v_m := DInterval.mem_mulNat 3 (DInterval.mem_mul hvl_m (DInterval.mem_add hvs0 hvs1))
  have hnI_lo :
      (DInterval.sub
        (DInterval.add (DInterval.mulNat 3 (DInterval.mul vlPt (DInterval.add (verts.get v).s0 (verts.get v).s1)))
          (DInterval.sub
            (DInterval.add (DInterval.mul (DInterval.neg qmI) (verts.get v).m0) (DInterval.mul pmI (verts.get v).m1))
            (DInterval.mul epI (diAbs5To9 (DInterval.add (verts.get v).m0 (verts.get v).m1)))))
        (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (DInterval.mul (ptDI r0BernLo) huPt))
          (DInterval.add (DInterval.mul quI (verts.get v).s0) (DInterval.mul puI (verts.get v).s1)))).lo.toReal ≤
        N_v := by
    have hm := (DInterval.mem_sub (DInterval.mem_add h3v_m hlin_m) hpen_m).1
    dsimp [N_v, p_m, q_m, e_p] at hm ⊢
    linarith only [hm, show ((3 : Nat) : ℝ) * (v_l * (vS0 v + vS1 v)) = 3 * v_l * (vS0 v + vS1 v) by ring,
      show (3 / 2 : ℝ) * (r0BernLo.toReal * h_u) = (3 / 2 : ℝ) * r0BernLo.toReal * h_u by ring]
  generalize hnLo_def : (DInterval.sub
    (DInterval.add (DInterval.mulNat 3 (DInterval.mul vlPt (DInterval.add (verts.get v).s0 (verts.get v).s1)))
      (DInterval.sub
        (DInterval.add (DInterval.mul (DInterval.neg qmI) (verts.get v).m0) (DInterval.mul pmI (verts.get v).m1))
        (DInterval.mul epI (diAbs5To9 (DInterval.add (verts.get v).m0 (verts.get v).m1)))))
    (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (DInterval.mul (ptDI r0BernLo) huPt))
      (DInterval.add (DInterval.mul quI (verts.get v).s0) (DInterval.mul puI (verts.get v).s1)))).lo = nLo at hnI_lo ⊢
  clear hnLo_def
  rw [SInt.toReal_add]
  have hden_pg : (⟨hl3Lo, hu3Hi⟩ : DInterval).posGuard = true := hhl3_pos
  have hhu_pos : 0 < h_u := (hhl_pos.trans_le hh.1).trans_le hh.2
  have hq_hu : (divIccPosDI (ptDI nLo) ⟨hl3Lo, hu3Hi⟩).lo.toReal ≤ N_v / h_u ^ 3 :=
    (mem_divIccPosDI hden_pg (ptDI_mem_self nLo) hhu3_m).1.trans
      (div_le_div_of_nonneg_right hnI_lo (pow_pos hhu_pos 3).le)
  have hq_hl : (divIccPosDI (ptDI nLo) ⟨hl3Lo, hu3Hi⟩).lo.toReal ≤ N_v / h_l ^ 3 :=
    (mem_divIccPosDI hden_pg (ptDI_mem_self nLo) hhl3_m).1.trans
      (div_le_div_of_nonneg_right hnI_lo (pow_pos hhl_pos 3).le)
  split_ifs
  · linarith [hq_hu]
  · linarith [hq_hl]

private theorem buildHRhoAndDef16DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {verts : Grid16 Vert4D}
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI a0MinI a0MaxPt a1MinI a1MaxPt : DInterval}
    {pmI qmI epI vlPt vuPt v1m2vI rcapI : DInterval}
    {useDef : Bool} {dcapHi : SInt} {hRhoLo hDefLo : Grid16 SInt}
    {p_l p_u v_l v_u r_cap a₀ a₁ : ℝ} {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hv_lo : 0 ≤ v_l) (hv_hi : v_u ≤ 1 / 4)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hvI_eq : vI.lo.toReal = v_l ∧ vI.hi.toReal = v_u)
    (hpm_m : pmI.mem ((p_l + p_u) / 2))
    (hqm_m : qmI.mem (1 - (p_l + p_u) / 2))
    (hep_m : epI.mem ((p_u - p_l) / 2))
    (hvl_m : vlPt.mem v_l) (hvu_m : vuPt.mem v_u)
    (hv1m2v_lo : v1m2vI.lo.toReal ≤ v_l * (1 - 2 * v_l))
    (hrcap_nn : 0 ≤ r_cap) (hrcap_m : rcapI.mem r_cap) (hrho_le : thirdAbsoluteMoment P ≤ r_cap)
    (ha0l_m : a0MinI.mem a0MinI.lo.toReal) (ha0_m : a0MaxPt.mem a0MaxPt.lo.toReal)
    (ha0_in : a₀ ∈ Icc a0MinI.lo.toReal a0MaxPt.lo.toReal)
    (ha1l_m : a1MinI.mem a1MinI.lo.toReal) (ha1_m : a1MaxPt.mem a1MaxPt.lo.toReal)
    (ha1_in : a₁ ∈ Icc a1MinI.lo.toReal a1MaxPt.lo.toReal)
    (hdcap_ok : useDef = true → 0 ≤ dcapHi.toReal ∧ supportGapDefect P ≤ dcapHi.toReal)
    (hhp_def :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * s0v * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) +
        p * s1v * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) -
        (sigmaLo5To9Real + 1) * q * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (sigmaLo5To9Real - 1) * p * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
          supportGapDefect P * (signScaleH P) ^ 3)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_nn : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v)
    (hv_mem : ∀ v, (verts.get v).s0.mem (vS0 v) ∧ (verts.get v).s1.mem (vS1 v) ∧
      (verts.get v).m0.mem (vM0 v) ∧ (verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (h : buildHRhoAndDef16DI verts plI puI vI qlI quI s0lI s0uI s1lI s1uI
      a0MinI a0MaxPt a1MinI a1MaxPt pmI qmI epI vlPt vuPt v1m2vI rcapI useDef dcapHi =
      some (hRhoLo, hDefLo)) :
    ∃ H_rho_mu H_def_mu : ℝ,
      H_rho_mu ≤ 0 ∧ (∑ v, w v * (hRhoLo.get v).toReal) ≤ H_rho_mu ∧
      H_def_mu ≤ 0 ∧ (useDef = true → (∑ v, w v * (hDefLo.get v).toReal) ≤ H_def_mu) := by
  unfold buildHRhoAndDef16DI at h
  obtain ⟨_, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨hall_ok, h2⟩ := guard_cond_eq_some h1; clear h1
  simp only [Grid16.forceSInt_eq, Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨hhr_eq, hhd_eq⟩
  have hall_v := (Grid16.all_eq_true_iff _ verts).mp hall_ok
  have hvX_nn : ∀ v : Fin 4 × Fin 4, 0 ≤ v_u + (1 - p_l) * vS0 v + p_u * vS1 v := fun v =>
    add_nonneg (add_nonneg (hv_lo.trans (hv.1.trans hv.2))
      (mul_nonneg (by linarith [hp.1, hp.2, hpu1]) (hv_nn v).1))
      (mul_nonneg (hpl0.trans (hp.1.trans hp.2)) (hv_nn v).2)
  -- 1. `H_rho`:
  obtain ⟨hHrho_np, hHrho_conc⟩ :=
    lagrangianHRho_nonpos_and_concave hP hpl0 hpu1 hp hv_lo hv_hi hv hrcap_nn hrho_le
  have hr_sum_le :
      (∑ v : Fin 4 × Fin 4, w v * (hRhoLo.get v).toReal) ≤
        lagrangianHRho (v_l * (1 - 2 * v_l)) v_l v_u (1 - p_l) p_u
          (1 - (p_l + p_u) / 2) ((p_l + p_u) / 2) ((p_u - p_l) / 2) r_cap
          (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P)
          (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)
          (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P)
          (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) := by
    rw [← hhr_eq]
    refine le_trans ?_
      (hHrho_conc Finset.univ w vS0 vS1 vM0 vM1 (fun v _ => hw_nn v) hw_sum
        (fun v _ => hvX_nn v) hs0_eq hs1_eq hm0_eq hm1_eq)
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    rw [Grid16.get_map, Grid16.get_map]
    have his := hall_v v
    obtain ⟨h3UpHi, hrpow_eq⟩ := Option.isSome_iff_exists.mp his
    rw [hrpow_eq]
    dsimp only
    obtain ⟨hvs0, hvs1, hvm0, hvm1⟩ := hv_mem v
    have hxUp_hi : v_u + (1 - p_l) * vS0 v + p_u * vS1 v ≤
        (DInterval.add (DInterval.add vuPt (DInterval.mul quI (verts.get v).s0))
          (DInterval.mul puI (verts.get v).s1)).hi.toReal :=
      (DInterval.mem_add (DInterval.mem_add hvu_m (DInterval.mem_mul hqu_m hvs0))
        (DInterval.mem_mul hpu_m hvs1)).2
    have hrpow_hi := rpow32HiCheckedDI_sound hrpow_eq (hvX_nn v) hxUp_hi
    have hpos_lo := (DInterval.mem_add
      (DInterval.mem_add (ptDI_mem_self v1m2vI.lo)
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hvl_m (DInterval.mem_add hvs0 hvs1))))
      (DInterval.mem_sub (DInterval.mem_mul (DInterval.mem_neg hqm_m) hvm0)
        (DInterval.mem_neg (DInterval.mem_mul hpm_m hvm1)))).1
    have hneg1_hi := (DInterval.mem_mul hep_m (mem_diAbs5To9 (DInterval.mem_add hvm0 hvm1))).2
    have hneg2_hi : r_cap * (v_u + (1 - p_l) * vS0 v + p_u * vS1 v) ^ (3 / 2 : ℝ) ≤
        (DInterval.mul rcapI (ptDI h3UpHi)).hi.toReal :=
      (mul_le_mul_of_nonneg_left hrpow_hi hrcap_nn).trans
        (DInterval.mem_mul hrcap_m (ptDI_mem_self h3UpHi)).2
    simp only [SInt.toReal_sub, SInt.toReal_add]
    unfold lagrangianHRho
    linarith [hpos_lo, hv1m2v_lo, hneg1_hi, hneg2_hi,
      show ((3 : Nat) : ℝ) * (v_l * (vS0 v + vS1 v)) = 3 * v_l * (vS0 v + vS1 v) by ring]
  -- 2. `H_def`:
  cases useDef
  · refine ⟨_, 0, hHrho_np, hr_sum_le, le_rfl, fun hc => by cases hc⟩
  · obtain ⟨hd_nn, hd_le⟩ := hdcap_ok rfl
    obtain ⟨hσ3, _⟩ := sigmaLo5To9Real_bounds
    have hsig := sigmaLo5To9I_mem
    have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    have h3_m : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
    have hsigP3_m := DInterval.mem_add hsig h3_m
    have hsigP1_m := DInterval.mem_add hsig h1_m
    have hsigM1_m := DInterval.mem_sub hsig h1_m
    set bSigLo := bernoulliDefectSqLb5To9DI plI puI
    set fLo := inwardConcaveMinLo5To9DI a0MinI a0MaxPt a1MinI a1MaxPt
    set b0DefLo := SInt.add bSigLo (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi fLo))).lo
    set rawC0Lo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 3)))
      (DInterval.mulNat 6 a0MaxPt)).lo
    set cs0DefLo := mulNonnegIccLoDI qlI.lo quI.hi rawC0Lo
    set rawC1Lo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 1)))
      (DInterval.mulNat 6 a1MaxPt)).lo
    set cs1DefLo := mulNonnegIccLoDI plI.lo puI.hi rawC1Lo
    set p := (P (Ioi (0 : ℝ)) : ℝ)
    set q := 1 - p
    have hp0 : 0 ≤ p := hpl0.trans hp.1
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [hp.2, hpu1]
    have hv_mem_vI : vI.mem (p * q) := by rw [DInterval.mem, hvI_eq.1, hvI_eq.2]; exact hv
    have hbSig_le : bSigLo.toReal ≤ bernoulliDefectSq sigmaLo5To9Real p := by
      have h1 := bernoulliDefectSqLb5To9DI_sound hpl_m hpu_m
      have h2 := bernoulliDefectSq_ge_min_sub hσ3 hp
      have hsq : 0 ≤ (p_u - p_l) ^ 2 := sq_nonneg _
      linarith
    have hfLo_le : fLo.toReal ≤ inwardConcaveF a₀ a₁ :=
      (inwardConcaveMinLo5To9DI_sound ha0l_m ha0_m ha1l_m ha1_m).trans
        (inwardConcaveF_ge_min_corners ha0_in ha1_in)
    have hvf_le : (mulNonnegIccLoDI vI.lo vI.hi fLo).toReal ≤ (p * q) * inwardConcaveF a₀ a₁ :=
      mulNonnegIccLoDI_le (mul_nonneg hp0 hq0) hv_mem_vI hfLo_le
    have hb0_le : b0DefLo.toReal ≤ bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ := by
      dsimp [b0DefLo]; rw [SInt.toReal_add]
      have hm6 : (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi fLo))).lo.toReal ≤
          6 * (mulNonnegIccLoDI vI.lo vI.hi fLo).toReal := by
        simpa using (DInterval.mem_mulNat 6 (ptDI_mem_self (mulNonnegIccLoDI vI.lo vI.hi fLo))).1
      linarith [hbSig_le, hvf_le, hm6]
    have hraw0_le : rawC0Lo.toReal ≤ 3 * p * (sigmaLo5To9Real + 3) - 6 * a₀ := by
      have hm := (DInterval.mem_sub
        (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hpl_m) hsigP3_m)
        (by simpa using DInterval.mem_mulNat 6 ha0_m)).1
      have hp_step : 3 * p_l * (sigmaLo5To9Real + 3) ≤ 3 * p * (sigmaLo5To9Real + 3) :=
        mul_le_mul_of_nonneg_right (by linarith [hp.1]) (by linarith)
      linarith [hm, hp_step, ha0_in.2]
    have hraw1_le : rawC1Lo.toReal ≤ 3 * q * (sigmaLo5To9Real + 1) - 6 * a₁ := by
      have hm := (DInterval.mem_sub
        (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hql_m) hsigP1_m)
        (by simpa using DInterval.mem_mulNat 6 ha1_m)).1
      have hq_step : 3 * (1 - p_u) * (sigmaLo5To9Real + 1) ≤ 3 * q * (sigmaLo5To9Real + 1) :=
        mul_le_mul_of_nonneg_right (by dsimp [q]; linarith [hp.2]) (by linarith)
      linarith [hm, hq_step, ha1_in.2]
    have hq_icc : q ∈ Icc qlI.lo.toReal quI.hi.toReal :=
      ⟨hql_m.1.trans (by dsimp [q]; linarith [hp.2]), LE.le.trans (by dsimp [q]; linarith [hp.1]) hqu_m.2⟩
    have hp_icc : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
      ⟨hpl_m.1.trans hp.1, hp.2.trans hpu_m.2⟩
    have hcs0_le : cs0DefLo.toReal ≤ q * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) :=
      mulNonnegIccLoDI_le hq0 hq_icc hraw0_le
    have hcs1_le : cs1DefLo.toReal ≤ p * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) :=
      mulNonnegIccLoDI_le hp0 hp_icc hraw1_le
    have hs0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P := integral_nonneg fun _ => sq_nonneg _
    have hs1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P := integral_nonneg fun _ => sq_nonneg _
    have hhp_const :
        b0DefLo.toReal + cs0DefLo.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
          cs1DefLo.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
        bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
          q * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) +
          p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) := by
      have hm0 := mul_le_mul_of_nonneg_right hcs0_le hs0_nn
      have hm1 := mul_le_mul_of_nonneg_right hcs1_le hs1_nn
      linarith [hb0_le, hm0, hm1,
        show q * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
          q * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) by ring,
        show p * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
          p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) by ring]
    obtain ⟨hHdef_np, hHdef_conc⟩ :=
      lagrangianHDef_nonpos_and_concave hP (by linarith : 1 ≤ sigmaLo5To9Real)
        hpl0 hpu1 hp hv.2 hd_nn hd_le hhp_const hhp_def
    refine ⟨_, _, hHrho_np, hr_sum_le, hHdef_np, fun _ => ?_⟩
    rw [← hhd_eq]
    refine le_trans ?_
      (hHdef_conc Finset.univ w vS0 vS1 vM0 vM1 (fun v _ => hw_nn v) hw_sum
        (fun v _ => hvX_nn v) hs0_eq hs1_eq hm0_eq hm1_eq)
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    rw [Grid16.get_map, Grid16.get_map]
    have his := hall_v v
    obtain ⟨h3UpHi, hrpow_eq⟩ := Option.isSome_iff_exists.mp his
    rw [hrpow_eq]
    simp only [↓reduceIte]
    obtain ⟨hvs0, hvs1, hvm0, hvm1⟩ := hv_mem v
    have hxUp_hi : v_u + (1 - p_l) * vS0 v + p_u * vS1 v ≤
        (DInterval.add (DInterval.add vuPt (DInterval.mul quI (verts.get v).s0))
          (DInterval.mul puI (verts.get v).s1)).hi.toReal :=
      (DInterval.mem_add (DInterval.mem_add hvu_m (DInterval.mem_mul hqu_m hvs0))
        (DInterval.mem_mul hpu_m hvs1)).2
    have hrpow_hi := rpow32HiCheckedDI_sound hrpow_eq (hvX_nn v) hxUp_hi
    have hlin_lo := (DInterval.mem_add
      (DInterval.mem_add (ptDI_mem_self b0DefLo)
        (DInterval.mem_add (DInterval.mem_mul (ptDI_mem_self cs0DefLo) hvs0)
          (DInterval.mem_mul (ptDI_mem_self cs1DefLo) hvs1)))
      (DInterval.mem_add (DInterval.mem_mul (DInterval.mem_neg (DInterval.mem_mul hsigP1_m hqm_m)) hvm0)
        (DInterval.mem_mul (DInterval.mem_mul hsigM1_m hpm_m) hvm1))).1
    have habs_hi := (DInterval.mem_mul hep_m
      (DInterval.mem_add (DInterval.mem_mul hsigP1_m (mem_diAbs5To9 hvm0))
        (DInterval.mem_mul hsigM1_m (mem_diAbs5To9 hvm1)))).2
    have hcap_hi : dcapHi.toReal * (v_u + (1 - p_l) * vS0 v + p_u * vS1 v) ^ (3 / 2 : ℝ) ≤
        (DInterval.mul (ptDI dcapHi) (ptDI h3UpHi)).hi.toReal :=
      (mul_le_mul_of_nonneg_left hrpow_hi hd_nn).trans
        (DInterval.mem_mul (ptDI_mem_self dcapHi) (ptDI_mem_self h3UpHi)).2
    simp only [SInt.toReal_sub]
    unfold lagrangianHDef
    linarith [hlin_lo, habs_hi, hcap_hi]

private theorem outerRayNegLoopDI_sound (n : Nat) {s0uI s1uI : DInterval} {s0u s1u : ℝ}
    (hs0u : s0uI.mem s0u) (hs1u : s1uI.mem s1u) (hs0u_nn : 0 ≤ s0u) (hs1u_nn : 0 ≤ s1u)
    {bPmf : List DInterval} {b_hi : Nat → ℝ}
    (hb : ∀ j ≤ n, ∃ bjI, listGetOpt bPmf j = some bjI ∧ b_hi j = bjI.hi.toReal) :
    ∀ (rem idx : Nat) (acc zOut : SInt),
      idx + rem ≤ n + 1 →
      outerRayNegLoopDI n s0uI s1uI bPmf rem idx acc = some zOut →
      acc.toReal + (∑ r ∈ Finset.range rem,
        b_hi (idx + r) * (((n - (idx + r) : ℕ) * s0u + ((idx + r : ℕ) : ℝ) * s1u) /
          (((n - (idx + r) : ℕ) * s0u + ((idx + r : ℕ) : ℝ) * s1u) + (((idx + r : ℕ) : ℝ) + 1 / 2) ^ 2))) ≤
        zOut.toReal
  | 0, _, acc, zOut, _, h => by injection h with he; subst he; simp
  | rem + 1, idx, acc, zOut, hle, h => by
    unfold outerRayNegLoopDI at h
    obtain ⟨bjI, hget, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hden_pg, h2⟩ := guard_cond_eq_some h1
    have hidx_le : idx ≤ n := by omega
    obtain ⟨bjI', hget', hb_eq⟩ := hb idx hidx_le
    rw [hget'] at hget; injection hget with hbj; subst bjI'
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    have hvj_m : (DInterval.add (DInterval.mulNat (Nat.sub n idx) s0uI) (DInterval.mulNat idx s1uI)).mem
        ((n - idx : ℕ) * s0u + (idx : ℝ) * s1u) :=
      DInterval.mem_add (by simpa using DInterval.mem_mulNat (n - idx) hs0u)
        (by simpa using DInterval.mem_mulNat idx hs1u)
    have hdj2_m : (DInterval.sq (DInterval.add (DInterval.ofNat idx) (DInterval.ofURat ⟨1, 2⟩))).mem
        (((idx : ℝ) + 1 / 2) ^ 2) :=
      DInterval.mem_sq (DInterval.mem_add (DInterval.mem_ofNat idx) hhalf)
    have hden_m := DInterval.mem_add hvj_m hdj2_m
    have hterm_hi := (DInterval.mem_mul (ptDI_mem_self bjI.hi)
      (DInterval.mem_divPos hden_pg hvj_m hden_m)).2
    have hih := outerRayNegLoopDI_sound n hs0u hs1u hs0u_nn hs1u_nn hb rem (Nat.add idx 1)
      (SInt.add acc (DInterval.mul (ptDI bjI.hi)
        (DInterval.divPos (DInterval.add (DInterval.mulNat (Nat.sub n idx) s0uI) (DInterval.mulNat idx s1uI))
          (DInterval.add (DInterval.add (DInterval.mulNat (Nat.sub n idx) s0uI) (DInterval.mulNat idx s1uI))
            (DInterval.sq (DInterval.add (DInterval.ofNat idx) (DInterval.ofURat ⟨1, 2⟩)))))).hi)
      zOut (by change (idx + 1) + rem ≤ n + 1; omega) h2
    rw [SInt.toReal_add] at hih
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [hb_eq]
    have hrest_eq :
        (∑ k ∈ Finset.range rem,
            b_hi (idx + (k + 1)) * (((n - (idx + (k + 1)) : ℕ) * s0u + ((idx + (k + 1) : ℕ) : ℝ) * s1u) /
              (((n - (idx + (k + 1)) : ℕ) * s0u + ((idx + (k + 1) : ℕ) : ℝ) * s1u) +
                (((idx + (k + 1) : ℕ) : ℝ) + 1 / 2) ^ 2))) =
          ∑ r ∈ Finset.range rem,
            b_hi (Nat.add idx 1 + r) * (((n - (Nat.add idx 1 + r) : ℕ) * s0u + ((Nat.add idx 1 + r : ℕ) : ℝ) * s1u) /
              (((n - (Nat.add idx 1 + r) : ℕ) * s0u + ((Nat.add idx 1 + r : ℕ) : ℝ) * s1u) +
                (((Nat.add idx 1 + r : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : idx + (k + 1) = Nat.add idx 1 + k := by change idx + (k + 1) = (idx + 1) + k; omega
      rw [he]
    rw [hrest_eq]
    linarith only [hih, hterm_hi]

private theorem checkOuterRays5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n : Nat} (hn : 0 < n) {puI s0uI s1uI huPt sqnHiPt : DInterval} {rConstLo : SInt}
    {bPmf : List DInterval} {rayNegOk rayPosOk : Bool} {p_u s0u s1u h_u : ℝ}
    (hp_hi : (P (Ioi (0 : ℝ)) : ℝ) ≤ p_u) (hpu1 : p_u ≤ 1) (hpu_m : puI.mem p_u)
    (hs0u_nn : 0 ≤ s0u) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤ s0u)
    (hs1u_nn : 0 ≤ s1u) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ s1u)
    (hhu_m : huPt.mem h_u) (hh_hi : signScaleH P ≤ h_u)
    (hsqn_m : sqnHiPt.mem sqnHiPt.lo.toReal) (hn_plus : Real.sqrt (n : ℝ) ≤ sqnHiPt.lo.toReal)
    (hr_le : rConstLo.toReal ≤ thirdAbsoluteMoment P)
    (hb_all : ∀ j ≤ n, ∃ bjI, listGetOpt bPmf j = some bjI ∧
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j ≤ bjI.hi.toReal)
    (h : checkOuterRays5To9DI tTree node512 n puI s0uI s1uI huPt sqnHiPt rConstLo bPmf =
      some (rayNegOk, rayPosOk)) :
    (rayNegOk = true → ∀ H : ℝ,
      (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H ≤ -(1 / 2 : ℝ) →
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000) ∧
    (rayPosOk = true → ∀ H : ℝ,
      (n : ℝ) + 1 / 2 ≤ (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H →
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000) := by
  unfold checkOuterRays5To9DI at h
  obtain ⟨hg, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨zNegHi, hz_eq, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  injection h2 with hp_eq
  rcases Prod.mk.inj hp_eq with ⟨hneg_eq, hpos_eq⟩
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨hr_pg, hden_pg⟩, _⟩
  have hr_pos : 0 < rConstLo.toReal := (DInterval.posGuard_iff (ptDI rConstLo)).mp hr_pg
  have hfac_m := DInterval.mem_divPos hr_pg hsqn_m (ptDI_mem_self rConstLo)
  have hfac_nn : 0 ≤ sqnHiPt.lo.toReal / rConstLo.toReal :=
    div_nonneg ((Real.sqrt_nonneg _).trans hn_plus) hr_pos.le
  refine ⟨?_, ?_⟩
  · intro hok H hz
    rw [← hneg_eq] at hok
    have hlt_t := ((SInt.blt_iff _ _).mp hok).trans_le target4097Lo_le
    let b_hi : Nat → ℝ := fun j =>
      match listGetOpt bPmf j with
      | some bjI => bjI.hi.toReal
      | none => 0
    have hb_loop : ∀ j ≤ n, ∃ bjI, listGetOpt bPmf j = some bjI ∧ b_hi j = bjI.hi.toReal := by
      intro j hj
      obtain ⟨bjI, hget, _⟩ := hb_all j hj
      exact ⟨bjI, hget, by simp [b_hi, hget]⟩
    have hb_range : ∀ j ∈ Finset.range (n + 1),
        signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j ≤ b_hi j := by
      intro j hj
      obtain ⟨bjI, hget, hle⟩ := hb_all j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      simpa [b_hi, hget] using hle
    have hsum_le := outerRayNegLoopDI_sound n hs0u_m hs1u_m hs0u_nn hs1u_nn hb_loop
      (Nat.add n 1) 0 SInt.zero zNegHi (by change 0 + (n + 1) ≤ n + 1; omega) hz_eq
    rw [SInt.toReal_zero, zero_add] at hsum_le
    have hsum_le' :
        (∑ j ∈ Finset.range (n + 1),
          b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
            (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2))) ≤ zNegHi.toReal := by
      simpa using hsum_le
    have hm_prod := (DInterval.mem_mul hfac_m (ptDI_mem_self zNegHi)).2
    have hcap := (mul_le_mul_of_nonneg_left hsum_le' hfac_nn).trans_lt (hm_prod.trans_lt hlt_t)
    exact outer_ray_neg_score_lt hP hn hz hs₀ hs₁ hb_range hr_pos hr_le hn_plus hcap
  · intro hok H hz
    rw [← hpos_eq] at hok
    have hlt_t := ((SInt.blt_iff _ _).mp hok).trans_le target4097Lo_le
    have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    have hnum_m : (DInterval.sub (DInterval.add (DInterval.ofNat n) (DInterval.ofURat ⟨1, 2⟩))
        (DInterval.mulNat n puI)).mem ((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) :=
      DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat n) hhalf)
        (by simpa using DInterval.mem_mulNat n hpu_m)
    have hden_m := DInterval.mem_mul hsqn_m hhu_m
    have harg_lo := (mem_divIccPosDI hden_pg hnum_m hden_m).1
    have hcdf_lo := gaussCDFLoFastDI_le htab harg_lo
    set cdfPosLo := gaussCDFLoFastDI tTree node512
      (divIccPosDI (DInterval.sub (DInterval.add (DInterval.ofNat n) (DInterval.ofURat ⟨1, 2⟩))
        (DInterval.mulNat n puI)) (DInterval.mul sqnHiPt huPt)).lo
    have honeM_hi : 1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (sqnHiPt.lo.toReal * h_u)) ≤
        (DInterval.sub (DInterval.ofNat 1) (ptDI cdfPosLo)).hi.toReal := by
      have hm := (DInterval.mem_sub h1_m (ptDI_mem_self cdfPosLo)).2
      linarith [hcdf_lo, hm]
    have hm_prod := (DInterval.mem_mul hfac_m
      (ptDI_mem_self (DInterval.sub (DInterval.ofNat 1) (ptDI cdfPosLo)).hi)).2
    have hcap := (mul_le_mul_of_nonneg_left honeM_hi hfac_nn).trans_lt (hm_prod.trans_lt hlt_t)
    exact outer_ray_pos_score_lt hP hn hz hp_hi hpu1 hh_hi hr_pos hr_le hn_plus hcap

private theorem buildM4VertsHiListDI_sound {P : ProbabilityMeasure ℝ} {n ke : Nat} {verts : Grid16 Vert4D}
    {a0MinI a0MaxPt a1MinI a1MaxPt : DInterval} {o0lLo o0uHi o1lLo o1uHi : SInt}
    {m4Hi : Grid16 SInt} {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (ha0_m : a0MaxPt.mem a0MaxPt.lo.toReal) (ha1_m : a1MaxPt.mem a1MaxPt.lo.toReal)
    (hw_nn : ∀ v, 0 ≤ w v)
    (hv_mem : ∀ v, (verts.get v).s0.mem (vS0 v) ∧ (verts.get v).s1.mem (vS1 v) ∧
      (verts.get v).m0.mem (vM0 v) ∧ (verts.get v).m1.mem (vM1 v))
    (hW4_trap : ∀ k ≤ n,
      (∫ ω, commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ^ 4
        ∂Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n) ≤
        ∑ v : Fin 4 × Fin 4, w v *
          ((n - k : ℕ) *
              max 0 (max ((a0MaxPt.lo.toReal - o0lLo.toReal) * vM0 v)
                ((a0MinI.lo.toReal - o0uHi.toReal) * vM0 v) +
                o0uHi.toReal * a0MaxPt.lo.toReal * vS0 v) +
            (k : ℝ) *
              max 0 (max ((o1uHi.toReal - a1MinI.lo.toReal) * vM1 v)
                ((o1lLo.toReal - a1MaxPt.lo.toReal) * vM1 v) +
                o1uHi.toReal * a1MaxPt.lo.toReal * vS1 v) +
            3 * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (vS0 v) ^ 2 +
              2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * vS0 v * vS1 v +
              (k : ℝ) * ((k : ℝ) - 1) * (vS1 v) ^ 2)))
    (hget : listGetOpt (buildM4VertsHiListDI n verts a0MinI a0MaxPt a1MinI a1MaxPt
      o0lLo o0uHi o1lLo o1uHi) ke = some m4Hi) :
    ke ≤ n ∧
      (∫ ω, commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2) ^ 4
        ∂Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n) ≤
        ∑ v, w v * (m4Hi.get v).toReal := by
  unfold buildM4VertsHiListDI at hget
  obtain ⟨hke_le, hm4_eq⟩ := eq_of_listGetOpt_buildList0ToN hget
  rw [Grid16.forceSInt_eq] at hm4_eq
  subst hm4_eq
  refine ⟨hke_le, (hW4_trap ke hke_le).trans ?_⟩
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
  dsimp only [id_eq]
  rw [Grid16.get_map]
  obtain ⟨hvs0, hvs1, hvm0, hvm1⟩ := hv_mem v
  have hc0a := DInterval.mem_sub ha0_m (ptDI_mem_self o0lLo)
  have hc0b := DInterval.mem_sub (ptDI_mem_self a0MinI.lo) (ptDI_mem_self o0uHi)
  have hc1a := DInterval.mem_sub (ptDI_mem_self o1uHi) (ptDI_mem_self a1MinI.lo)
  have hc1b := DInterval.mem_sub (ptDI_mem_self o1lLo) ha1_m
  have ho0a0 := DInterval.mem_mul (ptDI_mem_self o0uHi) ha0_m
  have ho1a1 := DInterval.mem_mul (ptDI_mem_self o1uHi) ha1_m
  have hcm0_hi : max ((a0MaxPt.lo.toReal - o0lLo.toReal) * vM0 v)
      ((a0MinI.lo.toReal - o0uHi.toReal) * vM0 v) ≤
      (SInt.max (DInterval.mul (DInterval.sub a0MaxPt (ptDI o0lLo)) (verts.get v).m0).hi
        (DInterval.mul (DInterval.sub (ptDI a0MinI.lo) (ptDI o0uHi)) (verts.get v).m0).hi).toReal := by
    rw [SInt.toReal_max]
    exact max_le_max (DInterval.mem_mul hc0a hvm0).2 (DInterval.mem_mul hc0b hvm0).2
  have hcm1_hi : max ((o1uHi.toReal - a1MinI.lo.toReal) * vM1 v)
      ((o1lLo.toReal - a1MaxPt.lo.toReal) * vM1 v) ≤
      (SInt.max (DInterval.mul (DInterval.sub (ptDI o1uHi) (ptDI a1MinI.lo)) (verts.get v).m1).hi
        (DInterval.mul (DInterval.sub (ptDI o1lLo) a1MaxPt) (verts.get v).m1).hi).toReal := by
    rw [SInt.toReal_max]
    exact max_le_max (DInterval.mem_mul hc1a hvm1).2 (DInterval.mem_mul hc1b hvm1).2
  have ht0_hi :
      max 0 (max ((a0MaxPt.lo.toReal - o0lLo.toReal) * vM0 v)
        ((a0MinI.lo.toReal - o0uHi.toReal) * vM0 v) + o0uHi.toReal * a0MaxPt.lo.toReal * vS0 v) ≤
      (SInt.maxZero (SInt.add
        (SInt.max (DInterval.mul (DInterval.sub a0MaxPt (ptDI o0lLo)) (verts.get v).m0).hi
          (DInterval.mul (DInterval.sub (ptDI a0MinI.lo) (ptDI o0uHi)) (verts.get v).m0).hi)
        (DInterval.mul (DInterval.mul (ptDI o0uHi) a0MaxPt) (verts.get v).s0).hi)).toReal := by
    rw [SInt.toReal_maxZero, SInt.toReal_add]
    exact max_le_max le_rfl (add_le_add hcm0_hi (DInterval.mem_mul ho0a0 hvs0).2)
  have ht1_hi :
      max 0 (max ((o1uHi.toReal - a1MinI.lo.toReal) * vM1 v)
        ((o1lLo.toReal - a1MaxPt.lo.toReal) * vM1 v) + o1uHi.toReal * a1MaxPt.lo.toReal * vS1 v) ≤
      (SInt.maxZero (SInt.add
        (SInt.max (DInterval.mul (DInterval.sub (ptDI o1uHi) (ptDI a1MinI.lo)) (verts.get v).m1).hi
          (DInterval.mul (DInterval.sub (ptDI o1lLo) a1MaxPt) (verts.get v).m1).hi)
        (DInterval.mul (DInterval.mul (ptDI o1uHi) a1MaxPt) (verts.get v).s1).hi)).toReal := by
    rw [SInt.toReal_maxZero, SInt.toReal_add]
    exact max_le_max le_rfl (add_le_add hcm1_hi (DInterval.mem_mul ho1a1 hvs1).2)
  have hpair_cast : ∀ m : Nat,
      ((if Nat.ble 1 m then Nat.mul m (Nat.sub m 1) else 0 : Nat) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    rcases m with _ | m'
    · simp
    · have hb : Nat.ble 1 (m' + 1) = true := Nat.ble_eq.mpr (by omega)
      simp only [hb, ↓reduceIte]
      change (((m' + 1) * m' : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1)
      push_cast; ring
  set nk := Nat.sub n ke
  have hnk_eq : nk = n - ke := rfl
  have hcross_coef : ((Nat.mul 2 (Nat.mul nk ke) : Nat) : ℝ) = 2 * ((n - ke : ℕ) : ℝ) * (ke : ℝ) := by
    change ((2 * (nk * ke) : ℕ) : ℝ) = _; rw [hnk_eq]; push_cast; ring
  have hcr_m := (DInterval.mem_add
    (DInterval.mem_add
      (DInterval.mem_mulNat (if Nat.ble 1 nk then Nat.mul nk (Nat.sub nk 1) else 0) (DInterval.mem_sq hvs0))
      (DInterval.mem_mulNat (Nat.mul 2 (Nat.mul nk ke)) (DInterval.mem_mul hvs0 hvs1)))
    (DInterval.mem_mulNat (if Nat.ble 1 ke then Nat.mul ke (Nat.sub ke 1) else 0) (DInterval.mem_sq hvs1))).2
  rw [hpair_cast nk, hpair_cast ke, hcross_coef, hnk_eq] at hcr_m
  generalize hcr_def : (DInterval.add
    (DInterval.add
      (DInterval.mulNat (if Nat.ble 1 nk then Nat.mul nk (Nat.sub nk 1) else 0) (DInterval.sq (verts.get v).s0))
      (DInterval.mulNat (Nat.mul 2 (Nat.mul nk ke)) (DInterval.mul (verts.get v).s0 (verts.get v).s1)))
    (DInterval.mulNat (if Nat.ble 1 ke then Nat.mul ke (Nat.sub ke 1) else 0) (DInterval.sq (verts.get v).s1))).hi =
    crossHi at hcr_m ⊢
  clear hcr_def
  generalize ht0_def : SInt.maxZero (SInt.add
    (SInt.max (DInterval.mul (DInterval.sub a0MaxPt (ptDI o0lLo)) (verts.get v).m0).hi
      (DInterval.mul (DInterval.sub (ptDI a0MinI.lo) (ptDI o0uHi)) (verts.get v).m0).hi)
    (DInterval.mul (DInterval.mul (ptDI o0uHi) a0MaxPt) (verts.get v).s0).hi) = t0Hi at ht0_hi ⊢
  clear ht0_def
  generalize ht1_def : SInt.maxZero (SInt.add
    (SInt.max (DInterval.mul (DInterval.sub (ptDI o1uHi) (ptDI a1MinI.lo)) (verts.get v).m1).hi
      (DInterval.mul (DInterval.sub (ptDI o1lLo) a1MaxPt) (verts.get v).m1).hi)
    (DInterval.mul (DInterval.mul (ptDI o1uHi) a1MaxPt) (verts.get v).s1).hi) = t1Hi at ht1_hi ⊢
  clear ht1_def
  have htot := (DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_mulNat nk (ptDI_mem_self t0Hi))
      (DInterval.mem_mulNat ke (ptDI_mem_self t1Hi)))
    (DInterval.mem_mulNat 3 (ptDI_mem_self crossHi))).2
  rw [hnk_eq] at htot ⊢
  have h3_eq : ((3 : Nat) : ℝ) * crossHi.toReal = 3 * crossHi.toReal := by norm_num
  rw [h3_eq] at htot
  have hm0 := mul_le_mul_of_nonneg_left ht0_hi (Nat.cast_nonneg (n - ke))
  have hm1 := mul_le_mul_of_nonneg_left ht1_hi (Nat.cast_nonneg ke)
  have hmc := mul_le_mul_of_nonneg_left hcr_m (by norm_num : (0 : ℝ) ≤ 3)
  linarith [htot, hm0, hm1, hmc,
    show 2 * ((n - ke : ℕ) : ℝ) * (ke : ℝ) * vS0 v * vS1 v =
      2 * ((n - ke : ℕ) : ℝ) * (ke : ℝ) * (vS0 v * vS1 v) by ring]

/-- Shared convex-combination Jensen step for weighted AM-GM MGF factors `P_prod * (w0 * q0 + w1 * q1)^n`. -/
private theorem mgf_amgm_jensen_16 {n j : Nat} (hn : 0 < n) (_hj : j ≤ n)
    {P₀ P₁ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ}
    {p0Pt p1Pt : DInterval} {q0V q1V facV : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ} {s₀ s₁ μ₀ μ₁ Q₀ Q₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hp0_m : p0Pt.mem P₀) (hp1_m : p1Pt.mem P₁)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hs0_eq : s₀ = ∑ v, w v * vS0 v) (hs1_eq : s₁ = ∑ v, w v * vS1 v)
    (hm0_eq : μ₀ = ∑ v, w v * vM0 v) (hm1_eq : μ₁ = ∑ v, w v * vM1 v)
    (hQ₀_nn : 0 ≤ Q₀) (hQ₀_le : Q₀ ≤ max 0 (a₀ + b₀ * s₀ + c₀ * μ₀))
    (hQ₁_nn : 0 ≤ Q₁) (hQ₁_le : Q₁ ≤ max 0 (a₁ + b₁ * s₁ + c₁ * μ₁))
    (hq0_v : ∀ v, max 0 (a₀ + b₀ * vS0 v + c₀ * vM0 v) / P₀ ≤ (q0V.get v).toReal)
    (hq1_v : ∀ v, max 0 (a₁ + b₁ * vS1 v + c₁ * vM1 v) / P₁ ≤ (q1V.get v).toReal)
    (hfac_eq : facV =
      let w0I := DInterval.ofURat ⟨Nat.sub n j, n⟩
      let w1I := DInterval.ofURat ⟨j, n⟩
      let pProdPt := ptDI (DInterval.mul (DInterval.pow p0Pt (Nat.sub n j)) (DInterval.pow p1Pt j)).hi
      Grid16.zipWith (fun q0 q1 =>
        (DInterval.mul pProdPt
          (DInterval.pow (DInterval.add (DInterval.mul w0I (ptDI q0)) (DInterval.mul w1I (ptDI q1))) n)).hi)
        q0V q1V) :
    P₀ ^ (n - j) * P₁ ^ j *
        (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n ≤
      ∑ v, w v * (facV.get v).toReal := by
  have hw0_v : (⟨Nat.sub n j, n⟩ : URat).valid = true := Nat.ble_eq.mpr hn
  have hw1_v : (⟨j, n⟩ : URat).valid = true := Nat.ble_eq.mpr hn
  have hw0_m : (DInterval.ofURat ⟨Nat.sub n j, n⟩).mem (((n - j : ℕ) : ℝ) / (n : ℝ)) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hw0_v
  have hw1_m : (DInterval.ofURat ⟨j, n⟩).mem ((j : ℝ) / (n : ℝ)) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hw1_v
  have hpProd_hi : P₀ ^ (n - j) * P₁ ^ j ≤
      (DInterval.mul (DInterval.pow p0Pt (Nat.sub n j)) (DInterval.pow p1Pt j)).hi.toReal :=
    (DInterval.mem_mul (DInterval.mem_pow hp0_m (n - j)) (DInterval.mem_pow hp1_m j)).2
  have hpProd_nn : 0 ≤ P₀ ^ (n - j) * P₁ ^ j := by positivity
  -- Convexity of `max 0 (a + b * s + c * m) / P`:
  have hq0_comb : Q₀ / P₀ ≤ ∑ v, w v * (q0V.get v).toReal := by
    have haff : a₀ + b₀ * s₀ + c₀ * μ₀ = ∑ v, w v * (a₀ + b₀ * vS0 v + c₀ * vM0 v) := by
      have ha_sum : a₀ = ∑ v : Fin 4 × Fin 4, w v * a₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [ha_sum, hs0_eq, hm0_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hmax_sum : max 0 (a₀ + b₀ * s₀ + c₀ * μ₀) ≤
        ∑ v, w v * max 0 (a₀ + b₀ * vS0 v + c₀ * vM0 v) := by
      refine max_le (Finset.sum_nonneg fun v _ => mul_nonneg (hw_nn v) (le_max_left 0 _)) ?_
      rw [haff]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw_nn v)
    have hdiv_le := div_le_div_of_nonneg_right (hQ₀_le.trans hmax_sum) hP₀.le
    rw [Finset.sum_div] at hdiv_le
    refine hdiv_le.trans (Finset.sum_le_sum fun v _ => ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hq0_v v) (hw_nn v)
  have hq1_comb : Q₁ / P₁ ≤ ∑ v, w v * (q1V.get v).toReal := by
    have haff : a₁ + b₁ * s₁ + c₁ * μ₁ = ∑ v, w v * (a₁ + b₁ * vS1 v + c₁ * vM1 v) := by
      have ha_sum : a₁ = ∑ v : Fin 4 × Fin 4, w v * a₁ := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [ha_sum, hs1_eq, hm1_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hmax_sum : max 0 (a₁ + b₁ * s₁ + c₁ * μ₁) ≤
        ∑ v, w v * max 0 (a₁ + b₁ * vS1 v + c₁ * vM1 v) := by
      refine max_le (Finset.sum_nonneg fun v _ => mul_nonneg (hw_nn v) (le_max_left 0 _)) ?_
      rw [haff]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw_nn v)
    have hdiv_le := div_le_div_of_nonneg_right (hQ₁_le.trans hmax_sum) hP₁.le
    rw [Finset.sum_div] at hdiv_le
    refine hdiv_le.trans (Finset.sum_le_sum fun v _ => ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hq1_v v) (hw_nn v)
  set r0 := ((n - j : ℕ) : ℝ) / (n : ℝ)
  set r1 := (j : ℝ) / (n : ℝ)
  have hr0_nn : 0 ≤ r0 := by dsimp [r0]; positivity
  have hr1_nn : 0 ≤ r1 := by dsimp [r1]; positivity
  let f : Fin 4 × Fin 4 → ℝ := fun v => r0 * (q0V.get v).toReal + r1 * (q1V.get v).toReal
  have hf_nn : ∀ v, 0 ≤ f v := fun v => by
    have h0 : 0 ≤ (q0V.get v).toReal := (div_nonneg (le_max_left 0 _) hP₀.le).trans (hq0_v v)
    have h1 : 0 ≤ (q1V.get v).toReal := (div_nonneg (le_max_left 0 _) hP₁.le).trans (hq1_v v)
    exact add_nonneg (mul_nonneg hr0_nn h0) (mul_nonneg hr1_nn h1)
  have hbase_le : r0 * (Q₀ / P₀) + r1 * (Q₁ / P₁) ≤ ∑ v, w v * f v := by
    have hsum_eq : (∑ v, w v * f v) = r0 * (∑ v, w v * (q0V.get v).toReal) + r1 * (∑ v, w v * (q1V.get v).toReal) := by
      dsimp [f]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsum_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hq0_comb hr0_nn)
      (mul_le_mul_of_nonneg_left hq1_comb hr1_nn)
  have hpow_le : (r0 * (Q₀ / P₀) + r1 * (Q₁ / P₁)) ^ n ≤ (∑ v, w v * f v) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase_le n
  have hjensen : (∑ v, w v * f v) ^ n ≤ ∑ v, w v * (f v) ^ n := by
    simpa [smul_eq_mul] using
      (convexOn_pow n).map_sum_le (t := Finset.univ) (w := w) (p := f)
        (fun v _ => hw_nn v) hw_sum (fun v _ => hf_nn v)
  calc
    P₀ ^ (n - j) * P₁ ^ j * (r0 * (Q₀ / P₀) + r1 * (Q₁ / P₁)) ^ n
      ≤ P₀ ^ (n - j) * P₁ ^ j * (∑ v, w v * (f v) ^ n) :=
        mul_le_mul_of_nonneg_left (hpow_le.trans hjensen) hpProd_nn
    _ = ∑ v, w v * (P₀ ^ (n - j) * P₁ ^ j * (f v) ^ n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ v, w v * (facV.get v).toReal := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
        subst hfac_eq
        rw [Grid16.get_zipWith]
        have hm_pow := DInterval.mem_pow
          (DInterval.mem_add (DInterval.mem_mul hw0_m (ptDI_mem_self (q0V.get v)))
            (DInterval.mem_mul hw1_m (ptDI_mem_self (q1V.get v)))) n
        have hm_prod := (DInterval.mem_mul
          (ptDI_mem_self (DInterval.mul (DInterval.pow p0Pt (Nat.sub n j)) (DInterval.pow p1Pt j)).hi)
          hm_pow).2
        exact (mul_le_mul_of_nonneg_right hpProd_hi (pow_nonneg (hf_nn v) n)).trans hm_prod

private theorem mgf1Ts5To9_valid {tU : URat} (h : tU ∈ mgf1Ts5To9) : tU.valid = true := by
  unfold mgf1Ts5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  cases h

private theorem mgf2Ts5To9_valid {tU : URat} (h : tU ∈ mgf2Ts5To9) : tU.valid = true := by
  unfold mgf2Ts5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  cases h

private theorem buildMgf1TableDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n idx j : Nat} (hn : 0 < n) {verts : Grid16 Vert4D}
    {s0mI s1mI o0uPt a1MaxPt : DInterval}
    {s0m s1m : ℝ} {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hs0m_nn : 0 ≤ s0m) (hs0m_m : s0mI.mem s0m)
    (hs1m_nn : 0 ≤ s1m) (hs1m_m : s1mI.mem s1m)
    (ho0_pt : ∃ o0S, o0uPt = ptDI o0S ∧ 0 ≤ o0S.toReal ∧ ∀ᵐ u ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ u)
    (ha1_pt : ∃ a1S, a1MaxPt = ptDI a1S ∧ 0 ≤ a1S.toReal ∧ ∀ᵐ u ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ u)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, (verts.get v).s0.mem (vS0 v) ∧ (verts.get v).s1.mem (vS1 v) ∧
      (verts.get v).m0.mem (vM0 v) ∧ (verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt}
    (hget1 : listGetOpt (buildMgf1TableDI tTree node512 n verts s0mI s1mI o0uPt a1MaxPt) idx =
      some (some (tU, byJ)))
    (hget2 : listGetOpt byJ j = some (some facV)) :
    tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal) := by
  unfold buildMgf1TableDI at hget1
  rw [listGetOpt_map] at hget1
  obtain ⟨tU', ht_get, hmap_eq⟩ := Option.map_eq_some_iff.mp hget1
  have ht_v : tU'.valid = true := mgf1Ts5To9_valid (listGetOpt_mem ht_get)
  rcases ho0_pt with ⟨o0S, rfl, ho0_nn, ho0_ae⟩
  rcases ha1_pt with ⟨a1S, rfl, ha1_nn, ha1_ae⟩
  cases hm0_opt : oneSidedMgfValDeriv5To9DI tTree node512 s0mI (ptDI o0S) tU' with
  | none => rw [hm0_opt] at hmap_eq; cases hmap_eq
  | some p0 =>
    cases hm1_opt : oneSidedMgfValDeriv5To9DI tTree node512 s1mI (ptDI a1S) tU' with
    | none => rw [hm0_opt, hm1_opt] at hmap_eq; cases hmap_eq
    | some p1 =>
      rcases p0 with ⟨m0I, dm0I⟩
      rcases p1 with ⟨m1I, dm1I⟩
      rw [hm0_opt, hm1_opt] at hmap_eq
      dsimp only at hmap_eq
      by_cases hp_g : ((ptDI (SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m0I.hi)).posGuard &&
          (ptDI (SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m1I.hi)).posGuard) = true
      · simp only [hp_g, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmap_eq
        rcases hmap_eq with ⟨htu_eq, hbyJ_eq⟩
        subst htu_eq; subst hbyJ_eq
        obtain ⟨hj_le, hfac_opt⟩ := eq_of_listGetOpt_buildList0ToN hget2
        by_cases hj0 : Nat.beq j 0 = true
        · simp [hj0] at hfac_opt
        · have hj0_f := Bool.eq_false_iff.mpr hj0
          simp only [hj0_f, Bool.false_eq_true, ↓reduceIte, Grid16.forceSInt_eq, Option.some.injEq] at hfac_opt
          refine ⟨ht_v, hj_le, fun d => ?_⟩
          simp only [Bool.and_eq_true] at hp_g
          set p0S := SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m0I.hi
          set p1S := SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m1I.hi
          have hp0_pos : 0 < p0S.toReal := (DInterval.posGuard_iff (ptDI p0S)).mp hp_g.1
          have hp1_pos : 0 < p1S.toReal := (DInterval.posGuard_iff (ptDI p1S)).mp hp_g.2
          obtain ⟨m0_r, dm0_r, hm0_m, hdm0_m, hfac0⟩ :=
            oneSidedMgfValDeriv5To9DI_factor_sound htab (Mixture.negativeSignNoise P)
              (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_centered hP).1
              ht_v hs0m_nn hs0m_m ho0_nn ho0_ae hm0_opt
          obtain ⟨m1_r, dm1_r, hm1_m, hdm1_m, hfac1⟩ :=
            oneSidedMgfValDeriv5To9DI_factor_sound htab (Mixture.positiveSignNoise P)
              (Mixture.signNoises_integrable_sq hP).2 (Mixture.signNoises_centered hP).2
              ht_v hs1m_nn hs1m_m ha1_nn ha1_ae hm1_opt
          set Q₀ := max 0 ((m0_r - dm0_r * s0m) + dm0_r * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
            0 * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P))
          set Q₁ := max 0 ((m1_r - dm1_r * s1m) + dm1_r * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
            0 * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P))
          have hfac0' : (∫ x : ℝ, Real.exp (tU'.toReal * (-x)) ∂Mixture.negativeSignNoise P) ≤ Q₀ :=
            hfac0.trans (max_le_max le_rfl (by linarith))
          have hfac1' : (∫ x : ℝ, Real.exp (tU'.toReal * (-x)) ∂Mixture.positiveSignNoise P) ≤ Q₁ :=
            hfac1.trans (max_le_max le_rfl (by linarith))
          have hprob := prob_commonNoiseSum_le_chernoff_amgm_of_factors
            (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
            ho0_nn ha1_nn tU'.toReal_nonneg (le_max_left 0 _) (le_max_left 0 _)
            hp0_pos hp1_pos ho0_ae ha1_ae hfac0' hfac1' hn hj_le d
          have hjensen := mgf_amgm_jensen_16 hn hj_le
            (a₀ := m0_r - dm0_r * s0m) (b₀ := dm0_r) (c₀ := 0)
            (a₁ := m1_r - dm1_r * s1m) (b₁ := dm1_r) (c₁ := 0)
            hp0_pos hp1_pos
            (ptDI_mem_self p0S) (ptDI_mem_self p1S) hw_nn hw_sum hs0_eq hs1_eq hm0_eq hm1_eq
            (le_max_left 0 _) le_rfl (le_max_left 0 _) le_rfl
            (q0V := Grid16.map (fun v =>
              (DInterval.divPos (diMaxZero5To9 (DInterval.add m0I (DInterval.mul dm0I (DInterval.sub v.s0 s0mI))))
                (ptDI p0S)).hi) verts)
            (q1V := Grid16.map (fun v =>
              (DInterval.divPos (diMaxZero5To9 (DInterval.add m1I (DInterval.mul dm1I (DInterval.sub v.s1 s1mI))))
                (ptDI p1S)).hi) verts)
            (facV := facV)
            (fun v => by
              rw [Grid16.get_map]
              have hm := (DInterval.mem_divPos hp_g.1
                (mem_diMaxZero5To9 (DInterval.mem_add hm0_m (DInterval.mem_mul hdm0_m
                  (DInterval.mem_sub (hv_mem v).1 hs0m_m))))
                (ptDI_mem_self p0S)).2
              have heq : (m0_r - dm0_r * s0m) + dm0_r * vS0 v + 0 * vM0 v =
                  m0_r + dm0_r * (vS0 v - s0m) := by ring
              rwa [heq])
            (fun v => by
              rw [Grid16.get_map]
              have hm := (DInterval.mem_divPos hp_g.2
                (mem_diMaxZero5To9 (DInterval.mem_add hm1_m (DInterval.mem_mul hdm1_m
                  (DInterval.mem_sub (hv_mem v).2.1 hs1m_m))))
                (ptDI_mem_self p1S)).2
              have heq : (m1_r - dm1_r * s1m) + dm1_r * vS1 v + 0 * vM1 v =
                  m1_r + dm1_r * (vS1 v - s1m) := by ring
              rwa [heq])
            (by dsimp only at hfac_opt ⊢; exact hfac_opt)
          calc
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
                {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d}
              ≤ Real.exp (-tU'.toReal * d) *
                  (p0S.toReal ^ (n - j) * p1S.toReal ^ j *
                    (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / p0S.toReal) +
                      (j : ℝ) / (n : ℝ) * (Q₁ / p1S.toReal)) ^ n) := by
                simpa only [mul_assoc] using hprob
            _ ≤ Real.exp (-tU'.toReal * d) * (∑ v, w v * (facV.get v).toReal) :=
                mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
      · have hp_gf := Bool.eq_false_iff.mpr hp_g
        simp [hp_gf] at hmap_eq

private theorem buildMgf2TableDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n idx j : Nat} (hn : 0 < n) {verts : Grid16 Vert4D}
    {s0mI s1mI o0uPt o1uPt a0MaxPt a1MaxPt : DInterval}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (ho0_pt : ∃ o0S, o0uPt = ptDI o0S ∧ 0 ≤ o0S.toReal ∧ ∀ᵐ u ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ u)
    (ho1_pt : ∃ o1S, o1uPt = ptDI o1S ∧ 0 ≤ o1S.toReal ∧ ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ o1S.toReal)
    (ha0_pt : ∃ a0S, a0MaxPt = ptDI a0S ∧ 0 ≤ a0S.toReal ∧ ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a0S.toReal)
    (ha1_pt : ∃ a1S, a1MaxPt = ptDI a1S ∧ 0 ≤ a1S.toReal ∧ ∀ᵐ u ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ u)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (_hv_nn : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v)
    (hv_mem : ∀ v, (verts.get v).s0.mem (vS0 v) ∧ (verts.get v).s1.mem (vS1 v) ∧
      (verts.get v).m0.mem (vM0 v) ∧ (verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt}
    (hget1 : listGetOpt (buildMgf2TableDI tTree node512 n verts s0mI s1mI o0uPt o1uPt a0MaxPt a1MaxPt) idx =
      some (some (tU, byJ)))
    (hget2 : listGetOpt byJ j = some (some facV)) :
    tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal) := by
  unfold buildMgf2TableDI at hget1
  rw [listGetOpt_map] at hget1
  obtain ⟨tU', ht_get, hmap_eq⟩ := Option.map_eq_some_iff.mp hget1
  have ht_v : tU'.valid = true := mgf2Ts5To9_valid (listGetOpt_mem ht_get)
  rcases ho0_pt with ⟨o0S, rfl, ho0_nn, ho0_ae⟩
  rcases ho1_pt with ⟨o1S, rfl, ho1_nn, ho1_ae⟩
  rcases ha0_pt with ⟨a0S, rfl, ha0_nn, ha0_ae⟩
  rcases ha1_pt with ⟨a1S, rfl, ha1_nn, ha1_ae⟩
  cases hc0_opt : cubicSecantQ5To9DI tTree node512 (DInterval.neg (ptDI a0S)) (ptDI o0S) tU' with
  | none => rw [hc0_opt] at hmap_eq; cases hmap_eq
  | some q0 =>
    cases hc1_opt : cubicSecantQ5To9DI tTree node512 (DInterval.neg (ptDI o1S)) (ptDI a1S) tU' with
    | none => rw [hc0_opt, hc1_opt] at hmap_eq; cases hmap_eq
    | some q1 =>
      rcases q0 with ⟨c20I, c30I⟩
      rcases q1 with ⟨c21I, c31I⟩
      rw [hc0_opt, hc1_opt] at hmap_eq
      dsimp only at hmap_eq
      set p0S := SInt.max (DInterval.ofURat ⟨1, 20⟩).hi
        (DInterval.add (DInterval.ofNat 1) (DInterval.mul c20I s0mI)).hi
      set p1S := SInt.max (DInterval.ofURat ⟨1, 20⟩).hi
        (DInterval.add (DInterval.ofNat 1) (DInterval.mul c21I s1mI)).hi
      by_cases hp_g : ((ptDI p0S).posGuard && (ptDI p1S).posGuard) = true
      · simp only [hp_g, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmap_eq
        rcases hmap_eq with ⟨htu_eq, hbyJ_eq⟩
        subst htu_eq; subst hbyJ_eq
        obtain ⟨hj_le, hfac_opt⟩ := eq_of_listGetOpt_buildList0ToN hget2
        by_cases hj0 : Nat.beq j 0 = true
        · simp [hj0] at hfac_opt
        · have hj0_f := Bool.eq_false_iff.mpr hj0
          simp only [hj0_f, Bool.false_eq_true, ↓reduceIte, Grid16.forceSInt_eq, Option.some.injEq] at hfac_opt
          refine ⟨ht_v, hj_le, fun d => ?_⟩
          simp only [Bool.and_eq_true] at hp_g
          have hp0_pos : 0 < p0S.toReal := (DInterval.posGuard_iff (ptDI p0S)).mp hp_g.1
          have hp1_pos : 0 < p1S.toReal := (DInterval.posGuard_iff (ptDI p1S)).mp hp_g.2
          obtain ⟨hsp0, hc20_m, hc30_m⟩ :=
            cubicSecantQ5To9DI_sound htab ht_v (DInterval.mem_neg (ptDI_mem_self a0S))
              (ptDI_mem_self o0S) hc0_opt
          obtain ⟨hsp1, hc21_m, hc31_m⟩ :=
            cubicSecantQ5To9DI_sound htab ht_v (DInterval.mem_neg (ptDI_mem_self o1S))
              (ptDI_mem_self a1S) hc1_opt
          have hprob := prob_commonNoiseSum_le_chernoff_cubic_secant
            (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
            (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
            ho0_nn ha0_nn ha1_nn ho1_nn hsp0 hsp1 tU'.toReal_nonneg hp0_pos hp1_pos
            (ho0_ae.and ha0_ae) (ha1_ae.and ho1_ae) hn hj_le (d := d)
          dsimp only at hprob
          set t := tU'.toReal
          set c₂₀ := t ^ 2 * (o0S.toReal * expQuadRemainder (t * (-a0S.toReal)) -
            (-a0S.toReal) * expQuadRemainder (t * o0S.toReal)) / (o0S.toReal - (-a0S.toReal))
          set c₃₀ := t ^ 2 * (expQuadRemainder (t * o0S.toReal) -
            expQuadRemainder (t * (-a0S.toReal))) / (o0S.toReal - (-a0S.toReal))
          set c₂₁ := t ^ 2 * (a1S.toReal * expQuadRemainder (t * (-o1S.toReal)) -
            (-o1S.toReal) * expQuadRemainder (t * a1S.toReal)) / (a1S.toReal - (-o1S.toReal))
          set c₃₁ := t ^ 2 * (expQuadRemainder (t * a1S.toReal) -
            expQuadRemainder (t * (-o1S.toReal))) / (a1S.toReal - (-o1S.toReal))
          set Q₀ := max 0 (1 + c₂₀ * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) -
            c₃₀ * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P))
          set Q₁ := max 0 (1 + c₂₁ * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) -
            c₃₁ * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P))
          have hs0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P := integral_nonneg fun _ => sq_nonneg _
          have hs1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P := integral_nonneg fun _ => sq_nonneg _
          have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
          have hQ0_le_hi : Q₀ ≤ max 0 (1 + c20I.hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
              (-c₃₀) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P)) := by
            dsimp [Q₀]
            exact max_le_max le_rfl (by linarith [mul_le_mul_of_nonneg_right hc20_m.2 hs0_nn])
          have hQ1_le_hi : Q₁ ≤ max 0 (1 + c21I.hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
              (-c₃₁) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) := by
            dsimp [Q₁]
            exact max_le_max le_rfl (by linarith [mul_le_mul_of_nonneg_right hc21_m.2 hs1_nn])
          have hjensen := mgf_amgm_jensen_16 hn hj_le
            (a₀ := 1) (b₀ := c20I.hi.toReal) (c₀ := -c₃₀)
            (a₁ := 1) (b₁ := c21I.hi.toReal) (c₁ := -c₃₁)
            hp0_pos hp1_pos
            (ptDI_mem_self p0S) (ptDI_mem_self p1S) hw_nn hw_sum hs0_eq hs1_eq hm0_eq hm1_eq
            (le_max_left 0 _) hQ0_le_hi (le_max_left 0 _) hQ1_le_hi
            (q0V := Grid16.map (fun v =>
              (DInterval.divPos
                (diMaxZero5To9 (DInterval.sub (DInterval.add (DInterval.ofNat 1) (DInterval.mul (ptDI c20I.hi) v.s0))
                  (DInterval.mul c30I v.m0))) (ptDI p0S)).hi) verts)
            (q1V := Grid16.map (fun v =>
              (DInterval.divPos
                (diMaxZero5To9 (DInterval.sub (DInterval.add (DInterval.ofNat 1) (DInterval.mul (ptDI c21I.hi) v.s1))
                  (DInterval.mul c31I v.m1))) (ptDI p1S)).hi) verts)
            (facV := facV)
            (fun v => by
              rw [Grid16.get_map]
              have hm := (DInterval.mem_divPos hp_g.1
                (mem_diMaxZero5To9 (DInterval.mem_sub
                  (DInterval.mem_add h1_m (DInterval.mem_mul (ptDI_mem_self c20I.hi) (hv_mem v).1))
                  (DInterval.mem_mul hc30_m (hv_mem v).2.2.1)))
                (ptDI_mem_self p0S)).2
              have heq : 1 + c20I.hi.toReal * vS0 v + -c₃₀ * vM0 v =
                  1 + c20I.hi.toReal * vS0 v - c₃₀ * vM0 v := by ring
              rwa [heq])
            (fun v => by
              rw [Grid16.get_map]
              have hm := (DInterval.mem_divPos hp_g.2
                (mem_diMaxZero5To9 (DInterval.mem_sub
                  (DInterval.mem_add h1_m (DInterval.mem_mul (ptDI_mem_self c21I.hi) (hv_mem v).2.1))
                  (DInterval.mem_mul hc31_m (hv_mem v).2.2.2)))
                (ptDI_mem_self p1S)).2
              have heq : 1 + c21I.hi.toReal * vS1 v + -c₃₁ * vM1 v =
                  1 + c21I.hi.toReal * vS1 v - c₃₁ * vM1 v := by ring
              rwa [heq])
            (by dsimp only at hfac_opt ⊢; exact hfac_opt)
          calc
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
                {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d}
              ≤ Real.exp (-t * d) *
                  (p0S.toReal ^ (n - j) * p1S.toReal ^ j *
                    (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / p0S.toReal) +
                      (j : ℝ) / (n : ℝ) * (Q₁ / p1S.toReal)) ^ n) := by
                simpa only [mul_assoc] using hprob
            _ ≤ Real.exp (-t * d) * (∑ v, w v * (facV.get v).toReal) :=
                mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
      · have hp_gf := Bool.eq_false_iff.mpr hp_g
        simp [hp_gf] at hmap_eq

/-! ## 4. `ValidCellCountPrecomp5To9` and `buildCellCountPrecomp5To9DI_sound` -/

/-- Complete semantic invariant of `pre : CellCountPrecompDI` consumed by `FiveToNineCellCerts.lean`. -/
structure ValidCellCountPrecomp5To9 (P : ProbabilityMeasure ℝ) (n : Nat)
    (a₀ a₁ : ℝ) (pre : CellCountPrecompDI) : Prop where
  hn_eq : pre.n = n
  hn5 : 5 ≤ n
  hn9 : n ≤ 9
  pl_v : pre.plU.valid = true
  pu_v : pre.puU.valid = true
  pl0 : 0 ≤ pre.plU.toReal
  pu1 : pre.puU.toReal ≤ 1
  pl_pos : 0 < pre.plU.toReal
  ql_pos : 0 < 1 - pre.puU.toReal
  pl_m : pre.plI.mem pre.plU.toReal
  pu_m : pre.puI.mem pre.puU.toReal
  pm_m : pre.pmI.mem ((pre.plU.toReal + pre.puU.toReal) / 2)
  qm_m : pre.qmI.mem (1 - (pre.plU.toReal + pre.puU.toReal) / 2)
  ep_m : pre.epI.mem ((pre.puU.toReal - pre.plU.toReal) / 2)
  ql_m : pre.qlI.mem (1 - pre.puU.toReal)
  qu_m : pre.quI.mem (1 - pre.plU.toReal)
  v_lo_pos : 0 < pre.vI.lo.toReal
  v_hi_qtr : pre.vI.hi.toReal ≤ 1 / 4
  v_all : ∀ x ∈ Icc pre.plU.toReal pre.puU.toReal, pre.vI.mem (x * (1 - x))
  hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pre.plU.toReal pre.puU.toReal
  s0_in : ∃ s0l s0u, 0 ≤ s0l ∧ pre.s0lI.mem s0l ∧ pre.s0uI.mem s0u ∧
    (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u
  s1_in : ∃ s1l s1u, 0 ≤ s1l ∧ pre.s1lI.mem s1l ∧ pre.s1uI.mem s1u ∧
    (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u
  s1m_m : ∃ s1m ≥ 0, pre.s1mI.mem s1m
  hl_pos : 0 < pre.hlPt.lo.toReal
  hl_m : pre.hlPt.mem pre.hlPt.lo.toReal
  hu_m : pre.huPt.mem pre.huPt.hi.toReal
  h_in : signScaleH P ∈ Icc pre.hlPt.lo.toReal pre.huPt.hi.toReal
  sqn_m : pre.sqnI.mem (Real.sqrt (n : ℝ))
  o0_bounds : ∃ O₀ ≥ 0, pre.o0lLo.toReal ≤ O₀ ∧ O₀ ≤ pre.o0uHi.toReal ∧
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -O₀ ≤ u)
  o1_bounds : ∃ O₁ ≥ 0, pre.o1lLo.toReal ≤ O₁ ∧ O₁ ≤ pre.o1uHi.toReal ∧
    (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ O₁)
  a0_nn : 0 ≤ a₀
  a0Max_nn : 0 ≤ pre.a0MaxPt.lo.toReal
  a0Max_m : pre.a0MaxPt.mem pre.a0MaxPt.lo.toReal
  a0_in : a₀ ∈ Icc pre.a0MinI.lo.toReal pre.a0MaxPt.lo.toReal
  b0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀
  a1_nn : 0 ≤ a₁
  a1Max_nn : 0 ≤ pre.a1MaxPt.lo.toReal
  a1Max_m : pre.a1MaxPt.mem pre.a1MaxPt.lo.toReal
  a1_in : a₁ ∈ Icc pre.a1MinI.lo.toReal pre.a1MaxPt.lo.toReal
  b1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u
  rConst_pos : 0 < pre.rConstLo.toReal
  rConst_le : pre.rConstLo.toReal ≤ thirdAbsoluteMoment P
  rayNeg_sound : pre.rayNegOk = true → ∀ H : ℝ,
    (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H ≤ -(1 / 2 : ℝ) →
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000
  rayPos_sound : pre.rayPosOk = true → ∀ H : ℝ,
    (n : ℝ) + 1 / 2 ≤ (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H →
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000
  bPmf_mem : ∀ {j : Nat} {bjI : DInterval}, listGetOpt pre.bPmf j = some bjI →
    j ≤ n ∧ bjI.mem (signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j)
  bPmf_lo_nn : ∀ {j : Nat} {bjI : DInterval}, listGetOpt pre.bPmf j = some bjI →
    0 ≤ bjI.lo.toReal
  trap4D :
    ∃ (w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ) (H_rho_mu H_def_mu : ℝ),
      (∀ v, 0 ≤ w v) ∧
      (∑ v : Fin 4 × Fin 4, w v) = 1 ∧
      (∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v ∧
        (pre.verts.get v).s0.mem (vS0 v) ∧ (pre.verts.get v).s1.mem (vS1 v) ∧
        (pre.verts.get v).m0.mem (vM0 v) ∧ (pre.verts.get v).m1.mem (vM1 v)) ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = (∑ v, w v * vS0 v) ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = (∑ v, w v * vS1 v) ∧
      (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = (∑ v, w v * vM0 v) ∧
      (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = (∑ v, w v * vM1 v) ∧
      (∑ v, w v * (pre.rVertsLo.get v).toReal) ≤ thirdAbsoluteMoment P ∧
      (pre.useR4dOk = true → ∀ v, (1 / 4 : ℝ) < (pre.rVertsLo.get v).toReal) ∧
      H_rho_mu ≤ 0 ∧
      (∑ v, w v * (pre.hRhoLo.get v).toReal) ≤ H_rho_mu ∧
      H_def_mu ≤ 0 ∧
      (pre.useDef = true → (∑ v, w v * (pre.hDefLo.get v).toReal) ≤ H_def_mu) ∧
      (∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
        j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v)) ∧
      (∀ {j : Nat} {vmI : DInterval}, listGetOpt pre.vjM j = some vmI →
        j ≤ n ∧ ∃ vm ≥ 0, vmI.mem vm) ∧
      (∀ {j : Nat} {vh : SInt}, listGetOpt pre.vjHi j = some vh →
        j ≤ n ∧ 0 ≤ vh.toReal ∧
        (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
          (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ vh.toReal) ∧
      (∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
        j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v)) ∧
      (∀ {ke : Nat} {m4Hi : Grid16 SInt}, listGetOpt pre.m4VertsHi ke = some m4Hi →
        ke ≤ n ∧
        (∫ ω, commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2) ^ 4
          ∂Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n) ≤
          ∑ v, w v * (m4Hi.get v).toReal) ∧
      (∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
        listGetOpt pre.mgf1Table idx = some (some (tU, byJ)) →
        listGetOpt byJ j = some (some facV) →
        tU.valid = true ∧ j ≤ n ∧
        ∀ d : ℝ,
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
            Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal)) ∧
      (∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
        listGetOpt pre.mgf2Table idx = some (some (tU, byJ)) →
        listGetOpt byJ j = some (some facV) →
        tU.valid = true ∧ j ≤ n ∧
        ∀ d : ℝ,
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
            Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal))

theorem buildCellCountPrecomp5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    {plU puU s0lU s0uU s1lU s1uU : URat}
    {r_cap a₀ a₁ : ℝ} {st : RefineState5To9} {rlLo : SInt} {pre : CellCountPrecompDI}
    (hst : ValidRefineState5To9 P n plU.toReal puU.toReal s0lU.toReal s0uU.toReal
      s1lU.toReal s1uU.toReal r_cap a₀ a₁ st)
    (hrl_le : rlLo.toReal ≤ thirdAbsoluteMoment P)
    (h : buildCellCountPrecomp5To9DI tTree node512 n
      plU puU s0lU s0uU s1lU s1uU
      st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
      rlLo st.rUrat st.rcapI st.hasDcap st.dcapHi = some pre) :
    ValidCellCountPrecomp5To9 P n a₀ a₁ pre := by
  unfold buildCellCountPrecomp5To9DI at h
  obtain ⟨hg_val, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨hg_pos, h2⟩ := guard_cond_eq_some h1; clear h1
  obtain ⟨hg_h2, h3⟩ := guard_cond_eq_some h2; clear h2
  obtain ⟨sqLo, hsqLo_eq, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
  obtain ⟨sqHi, hsqHi_eq, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
  obtain ⟨hg_h3, h6⟩ := guard_cond_eq_some h5; clear h5
  obtain ⟨hg_out, h7⟩ := guard_cond_eq_some h6; clear h6
  obtain ⟨rVertsLo, hrv_eq, h8⟩ := Option.bind_eq_some_iff.mp h7; clear h7
  obtain ⟨⟨hRhoLo, hDefLo⟩, hhrd_eq, h9⟩ := Option.bind_eq_some_iff.mp h8; clear h8
  obtain ⟨⟨rayNegOk, rayPosOk⟩, hray_eq, h10⟩ := Option.bind_eq_some_iff.mp h9; clear h9
  injection h10 with hpre_eq
  subst hpre_eq
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg_val hg_pos hg_h2 hg_h3 hg_out
  rcases hg_val with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpl_v⟩, hpu_v⟩, hs0l_v⟩, hs0u_v⟩, hs1l_v⟩, hs1u_v⟩, ha0Min_v⟩, ha0Max_v⟩, ha1Min_v⟩, ha1Max_v⟩, hr_v⟩, _⟩
  rcases hg_pos with ⟨⟨hpl_pg, hql_pg⟩, hv_pg⟩
  rcases hg_h3 with ⟨⟨hhl_pg, hhl3_pos⟩, _⟩
  rcases hg_out with ⟨ho0_nb, ho1_nb⟩
  have hn_pos : 0 < n := by omega
  have hpl_m := DInterval.mem_ofURat hpl_v
  have hpu_m := DInterval.mem_ofURat hpu_v
  have hs0l_m := DInterval.mem_ofURat hs0l_v
  have hs0u_m := DInterval.mem_ofURat hs0u_v
  have hs1l_m := DInterval.mem_ofURat hs1l_v
  have hs1u_m := DInterval.mem_ofURat hs1u_v
  set vI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).1
  set qlI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).2.1
  set quI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).2.2
  obtain ⟨hv_m, hql_m, hqu_m, hv_hi_le_qtr⟩ :=
    vBounds5To9DI_sound hpl_v hpu_v hpl_m hpu_m hst.hp
  change vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) at hv_m
  change qlI.mem (1 - puU.toReal) at hql_m
  change quI.mem (1 - plU.toReal) at hqu_m
  change vI.hi.toReal ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal at hv_hi_le_qtr
  have hqtr_exact : (DInterval.ofURat ⟨1, 4⟩).hi.toReal = 1 / 4 := by
    have hv : (DInterval.ofURat ⟨1, 4⟩).hi = ⟨false, 288230376151711744⟩ := rfl
    rw [hv, sint_false_toReal]; norm_num
  have hv_hi_qtr : vI.hi.toReal ≤ 1 / 4 := hv_hi_le_qtr.trans_eq hqtr_exact
  have hv_lo_pos : 0 < vI.lo.toReal := (DInterval.posGuard_iff vI).mp hv_pg
  have hv_all : ∀ x ∈ Icc plU.toReal puU.toReal, vI.mem (x * (1 - x)) := fun x hx =>
    (vBounds5To9DI_sound hpl_v hpu_v hpl_m hpu_m hx).1
  have hv1m2v_lo : (v1m2vBounds5To9DI vI).lo.toReal ≤ vI.lo.toReal * (1 - 2 * vI.lo.toReal) := by
    have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    exact (DInterval.mem_mul (ptDI_mem_self vI.lo)
      (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self vI.lo)))).1
  -- `hlPt` and `huPt`:
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  obtain ⟨_, _, hhw⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hh2_eq : p * q + (q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P +
      p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = (signScaleH P) ^ 2 := by
    rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance Mixture.signNoiseBudget; rw [hqc]
  have hqs0_lo : (DInterval.mul qlI (DInterval.ofURat s0lU)).lo.toReal ≤
      q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
    (DInterval.mem_mul hql_m hs0l_m).1.trans
      (mul_le_mul (by dsimp [q]; linarith [hst.hp.2]) hst.hs₀.1 s0lU.toReal_nonneg (by linarith [hst.pu1]))
  have hqs0_hi : q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P ≤
      (DInterval.mul quI (DInterval.ofURat s0uU)).hi.toReal :=
    (mul_le_mul (by dsimp [q]; linarith [hst.hp.1]) hst.hs₀.2 (s0lU.toReal_nonneg.trans hst.hs₀.1)
      (by linarith [hst.hp.1.trans (hst.hp.2.trans hst.pu1)])).trans (DInterval.mem_mul hqu_m hs0u_m).2
  have hps1_lo : (DInterval.mul (DInterval.ofURat plU) (DInterval.ofURat s1lU)).lo.toReal ≤
      p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
    (DInterval.mem_mul hpl_m hs1l_m).1.trans
      (mul_le_mul hst.hp.1 hst.hs₁.1 s1lU.toReal_nonneg (hst.pl0.trans hst.hp.1))
  have hps1_hi : p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P ≤
      (DInterval.mul (DInterval.ofURat puU) (DInterval.ofURat s1uU)).hi.toReal :=
    (mul_le_mul hst.hp.2 hst.hs₁.2 (s1lU.toReal_nonneg.trans hst.hs₁.1) (hst.pl0.trans (hst.hp.1.trans hst.hp.2))).trans
      (DInterval.mem_mul hpu_m hs1u_m).2
  set h2Lo := SInt.add vI.lo (DInterval.add (DInterval.mul qlI (DInterval.ofURat s0lU))
    (DInterval.mul (DInterval.ofURat plU) (DInterval.ofURat s1lU))).lo
  set h2Hi := SInt.add vI.hi (DInterval.add (DInterval.mul quI (DInterval.ofURat s0uU))
    (DInterval.mul (DInterval.ofURat puU) (DInterval.ofURat s1uU))).hi
  have hh2_lo_le : h2Lo.toReal ≤ (signScaleH P) ^ 2 := by
    dsimp [h2Lo, DInterval.add]; rw [SInt.toReal_add, SInt.toReal_add, ← hh2_eq]
    linarith [hv_m.1, hqs0_lo, hps1_lo]
  have hh2_hi_ge : (signScaleH P) ^ 2 ≤ h2Hi.toReal := by
    dsimp [h2Hi, DInterval.add]; rw [SInt.toReal_add, SInt.toReal_add, ← hh2_eq]
    linarith [hv_m.2, hqs0_hi, hps1_hi]
  have hsqLo_m := mem_sqrtCheckedFast5To9 hsqLo_eq (ptDI_mem_self h2Lo)
  have hsqHi_m := mem_sqrtCheckedFast5To9 hsqHi_eq (ptDI_mem_self h2Hi)
  have hh_eq_sqrt : Real.sqrt ((signScaleH P) ^ 2) = signScaleH P := Real.sqrt_sq (signScaleH_pos hP).le
  have hh_in : signScaleH P ∈ Icc sqLo.lo.toReal sqHi.hi.toReal := by
    rw [← hh_eq_sqrt]
    exact ⟨hsqLo_m.1.trans (Real.sqrt_le_sqrt hh2_lo_le), (Real.sqrt_le_sqrt hh2_hi_ge).trans hsqHi_m.2⟩
  set hlPt := ptDI sqLo.lo
  set huPt := ptDI sqHi.hi
  have hhl_pos : 0 < sqLo.lo.toReal := (DInterval.posGuard_iff hlPt).mp hhl_pg
  have hhl_m := ptDI_mem_self sqLo.lo
  have hhu_m := ptDI_mem_self sqHi.hi
  have hhl3_m : (⟨(DInterval.pow hlPt 3).lo, (DInterval.pow huPt 3).hi⟩ : DInterval).mem (sqLo.lo.toReal ^ 3) :=
    ⟨(DInterval.mem_pow hhl_m 3).1,
     (pow_le_pow_left₀ hhl_pos.le (hh_in.1.trans hh_in.2) 3).trans (DInterval.mem_pow hhu_m 3).2⟩
  have hhu3_m : (⟨(DInterval.pow hlPt 3).lo, (DInterval.pow huPt 3).hi⟩ : DInterval).mem (sqHi.hi.toReal ^ 3) :=
    ⟨(DInterval.mem_pow hhl_m 3).1.trans (pow_le_pow_left₀ hhl_pos.le (hh_in.1.trans hh_in.2) 3),
     (DInterval.mem_pow hhu_m 3).2⟩
  -- Outward & inward sign-noise bounds:
  set rI := DInterval.ofURat st.rUrat
  have hr_m := DInterval.mem_ofURat hr_v
  have hr_nn : 0 ≤ st.rUrat.toReal := st.rUrat.toReal_nonneg
  obtain ⟨hO₀_nn, hO₁_nn, hout0, hout1⟩ := signNoise_outward_bounds_of_ae_abs_le hP hst.supp
  set O₀ := max 0 (signScaleH P * st.rUrat.toReal - p)
  set O₁ := max 0 (signScaleH P * st.rUrat.toReal - q)
  set o0lLo := SInt.maxZero (DInterval.sub (DInterval.mul hlPt rI) (DInterval.ofURat puU)).lo
  set o0uHi := (DInterval.sub (DInterval.mul huPt rI) (DInterval.ofURat plU)).hi
  set o1lLo := SInt.maxZero (DInterval.sub (DInterval.mul hlPt rI) quI).lo
  set o1uHi := (DInterval.sub (DInterval.mul huPt rI) qlI).hi
  have ho0u_nn : 0 ≤ o0uHi.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho0_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact lt_of_not_ge hlt)
  have ho1u_nn : 0 ≤ o1uHi.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho1_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact lt_of_not_ge hlt)
  have ho0_in : O₀ ∈ Icc o0lLo.toReal o0uHi.toReal := by
    refine ⟨?_, ?_⟩
    · dsimp [o0lLo]; rw [SInt.toReal_maxZero]
      refine max_le hO₀_nn ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhl_m hr_m) hpu_m).1
      have hpr := mul_le_mul hh_in.1 le_rfl hr_nn (signScaleH_pos hP).le
      exact (hm.trans (by linarith [hpr, hst.hp.2])).trans (le_max_right 0 _)
    · refine max_le ho0u_nn ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hpl_m).2
      have hpr := mul_le_mul hh_in.2 le_rfl hr_nn ((signScaleH_pos hP).le.trans hh_in.2)
      linarith [hm, hpr, hst.hp.1]
  have ho1_in : O₁ ∈ Icc o1lLo.toReal o1uHi.toReal := by
    refine ⟨?_, ?_⟩
    · dsimp [o1lLo]; rw [SInt.toReal_maxZero]
      refine max_le hO₁_nn ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhl_m hr_m) hqu_m).1
      have hpr := mul_le_mul hh_in.1 le_rfl hr_nn (signScaleH_pos hP).le
      exact (hm.trans (by dsimp [q]; linarith [hpr, hst.hp.1])).trans (le_max_right 0 _)
    · refine max_le ho1u_nn ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hql_m).2
      have hpr := mul_le_mul hh_in.2 le_rfl hr_nn ((signScaleH_pos hP).le.trans hh_in.2)
      dsimp [q]; linarith [hm, hpr, hst.hp.2]
  set a0MinI := DInterval.ofURat st.a0MinU
  set a0MaxI := DInterval.ofURat st.a0MaxU
  set a1MinI := DInterval.ofURat st.a1MinU
  set a1MaxI := DInterval.ofURat st.a1MaxU
  set a0MaxPt := ptDI a0MaxI.hi
  set a1MaxPt := ptDI a1MaxI.hi
  have ha0_nn : 0 ≤ a₀ := st.a0MinU.toReal_nonneg.trans hst.a0_in.1
  have ha1_nn : 0 ≤ a₁ := st.a1MinU.toReal_nonneg.trans hst.a1_in.1
  have ha0Min_nn : 0 ≤ a0MinI.lo.toReal := by
    dsimp [a0MinI]; unfold DInterval.ofURat; rw [sint_false_toReal]; positivity
  have ha1Min_nn : 0 ≤ a1MinI.lo.toReal := by
    dsimp [a1MinI]; unfold DInterval.ofURat; rw [sint_false_toReal]; positivity
  have ha0_in : a₀ ∈ Icc a0MinI.lo.toReal a0MaxPt.lo.toReal :=
    ⟨(DInterval.mem_ofURat ha0Min_v).1.trans hst.a0_in.1,
     hst.a0_in.2.trans (DInterval.mem_ofURat ha0Max_v).2⟩
  have ha1_in : a₁ ∈ Icc a1MinI.lo.toReal a1MaxPt.lo.toReal :=
    ⟨(DInterval.mem_ofURat ha1Min_v).1.trans hst.a1_in.1,
     hst.a1_in.2.trans (DInterval.mem_ofURat ha1Max_v).2⟩
  have ha0Max_nn : 0 ≤ a0MaxPt.lo.toReal := ha0_nn.trans ha0_in.2
  have ha1Max_nn : 0 ≤ a1MaxPt.lo.toReal := ha1_nn.trans ha1_in.2
  -- Midpoints `s0mI, s1mI`:
  obtain ⟨hs0m_v, hs0m_eq⟩ := uratMidReduced_spec hs0l_v hs0u_v
  obtain ⟨hs1m_v, hs1m_eq⟩ := uratMidReduced_spec hs1l_v hs1u_v
  set s0mI := DInterval.ofURat (uratMidReduced s0lU s0uU)
  set s1mI := DInterval.ofURat (uratMidReduced s1lU s1uU)
  have hs0m_m := DInterval.mem_ofURat hs0m_v
  have hs1m_m := DInterval.mem_ofURat hs1m_v
  -- 16-vertex trapezoid `signNoise_moments_mem_trapezoid4D`:
  set s0m_trap := if Nat.beq s0lU.num 0 then (0 : ℝ) else (uratMidReduced s0lU s0uU).toReal
  set s1m_trap := if Nat.beq s1lU.num 0 then (0 : ℝ) else (uratMidReduced s1lU s1uU).toReal
  obtain ⟨w, hw_nn, hw_sum, hs0_eq, hs1_eq, hm0_eq, hm1_eq, hW4_trap⟩ :=
    signNoise_moments_mem_trapezoid4D
      (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
      (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
      (s0m := s0m_trap) (s1m := s1m_trap)
      hO₀_nn ho0_in ha0_nn ha0_in hO₁_nn ho1_in ha1_nn ha1_in
      (hout0.and hst.b0) (hst.b1.and hout1) hst.hs₀ hst.hs₁
  set m_L0 := if 0 < o0uHi.toReal then 2 * s0m_trap / o0uHi.toReal - o0uHi.toReal else 0
  set b_L0 := if 0 < o0uHi.toReal then -(s0m_trap ^ 2 / o0uHi.toReal) else 0
  set m_U0 := if 0 < a0MaxPt.lo.toReal then a0MaxPt.lo.toReal - 2 * s0m_trap / a0MaxPt.lo.toReal else 0
  set b_U0 := if 0 < a0MaxPt.lo.toReal then s0m_trap ^ 2 / a0MaxPt.lo.toReal else 0
  set m_L1 := if 0 < a1MaxPt.lo.toReal then -a1MaxPt.lo.toReal + 2 * s1m_trap / a1MaxPt.lo.toReal else 0
  set b_L1 := if 0 < a1MaxPt.lo.toReal then -(s1m_trap ^ 2 / a1MaxPt.lo.toReal) else 0
  set m_U1 := if 0 < o1uHi.toReal then o1uHi.toReal - 2 * s1m_trap / o1uHi.toReal else 0
  set b_U1 := if 0 < o1uHi.toReal then s1m_trap ^ 2 / o1uHi.toReal else 0
  let vS0 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertS s0lU.toReal s0uU.toReal ij.1
  let vS1 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertS s1lU.toReal s1uU.toReal ij.2
  let vM0 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertM s0lU.toReal s0uU.toReal m_L0 b_L0 m_U0 b_U0 ij.1
  let vM1 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertM s1lU.toReal s1uU.toReal m_L1 b_L1 m_U1 b_U1 ij.2
  have hv_nn : ∀ v : Fin 4 × Fin 4, 0 ≤ vS0 v ∧ 0 ≤ vS1 v := fun ⟨i, j⟩ =>
    ⟨by fin_cases i <;> simp [vS0, trap2DVertS, s0lU.toReal_nonneg, s0uU.toReal_nonneg],
     by fin_cases j <;> simp [vS1, trap2DVertS, s1lU.toReal_nonneg, s1uU.toReal_nonneg]⟩
  have hverts_mem := buildTrapezoid16VertsDI_sound
    (s0lU := s0lU) (s1lU := s1lU)
    (s0lI := DInterval.ofURat s0lU) (s0uI := DInterval.ofURat s0uU) (s0mI := s0mI)
    (s1lI := DInterval.ofURat s1lU) (s1uI := DInterval.ofURat s1uU) (s1mI := s1mI)
    (o0uPt := ptDI o0uHi) (o1uPt := ptDI o1uHi)
    (a0MaxPt := a0MaxPt) (a1MaxPt := a1MaxPt)
    rfl rfl hs0l_v hs1l_v
    hs0l_m hs0u_m hs0m_m hs1l_m hs1u_m hs1m_m
    ho0u_nn ⟨rfl, rfl⟩ ho1u_nn ⟨rfl, rfl⟩ ha0Max_nn ⟨rfl, rfl⟩ ha1Max_nn ⟨rfl, rfl⟩
  -- `pmI, qmI, epI`:
  have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpm_m := DInterval.mem_divNat (DInterval.mem_add hpl_m hpu_m) (by decide : 0 < 2)
  have hqm_m := DInterval.mem_sub h1_m hpm_m
  have hep_m := DInterval.mem_divNat (DInterval.mem_sub hpu_m hpl_m) (by decide : 0 < 2)
  -- `rVertsLo`:
  have hrVerts_le := buildRVertsLoDI_sound hP hst.hp hv_lo_pos hv_hi_qtr hv_m hhl_pos hh_in
    hpm_m hqm_m hep_m (ptDI_mem_self vI.lo) (ptDI_mem_self vI.hi) hqu_m hpu_m hhu_m
    hhl3_pos hhl3_m hhu3_m hw_nn hw_sum hverts_mem hs0_eq hs1_eq hm0_eq hm1_eq hrv_eq
  -- `hRhoLo, hDefLo`:
  have hrcap_nn : 0 ≤ r_cap := hP.thirdAbsoluteMoment_pos.le.trans hst.ρ_le
  have ha0Min_lo_m : a0MinI.mem a0MinI.lo.toReal :=
    ⟨le_rfl, (DInterval.mem_ofURat ha0Min_v).1.trans (DInterval.mem_ofURat ha0Min_v).2⟩
  have ha1Min_lo_m : a1MinI.mem a1MinI.lo.toReal :=
    ⟨le_rfl, (DInterval.mem_ofURat ha1Min_v).1.trans (DInterval.mem_ofURat ha1Min_v).2⟩
  obtain ⟨H_rho_mu, H_def_mu, hHrho_np, hHrho_le, hHdef_np, hHdef_le⟩ :=
    buildHRhoAndDef16DI_sound hP hst.pl0 hst.pu1 hst.hp hv_lo_pos.le hv_hi_qtr hv_m
      hpl_m hpu_m hql_m hqu_m ⟨rfl, rfl⟩ hpm_m hqm_m hep_m
      (ptDI_mem_self vI.lo) (ptDI_mem_self vI.hi) hv1m2v_lo
      hrcap_nn hst.rcap_m hst.ρ_le
      ha0Min_lo_m (ptDI_mem_self a0MaxI.hi) ha0_in ha1Min_lo_m (ptDI_mem_self a1MaxI.hi) ha1_in
      hst.dcap_ok hst.hp_def hw_nn hw_sum hv_nn hverts_mem hs0_eq hs1_eq hm0_eq hm1_eq hhrd_eq
  -- `rConstLo`, `bPmf`, `sqnI`, `outerRays`:
  set rConstLo := SInt.max (DInterval.ofNat 1).lo rlLo
  have hone_lo : (DInterval.ofNat 1).lo.toReal = 1 := by
    unfold DInterval.ofNat; rw [sint_false_toReal]; unfold prawitzGridScale; norm_num
  have hrConst_pos : 0 < rConstLo.toReal := by
    dsimp [rConstLo]; rw [SInt.toReal_max, hone_lo]; exact zero_lt_one.trans_le (le_max_left _ _)
  have hrConst_le : rConstLo.toReal ≤ thirdAbsoluteMoment P := by
    dsimp [rConstLo]; rw [SInt.toReal_max, hone_lo]
    exact max_le hP.one_le_thirdAbsoluteMoment hrl_le
  set bPmf := buildList0ToN (fun j => binomPmfBounds5To9DI n plU puU (DInterval.ofURat plU) (DInterval.ofURat puU) j) n
  have hbPmf_mem : ∀ {j : Nat} {bjI : DInterval}, listGetOpt bPmf j = some bjI →
      j ≤ n ∧ bjI.mem (signBinomWeight n p j) := by
    intro j bjI hget
    obtain ⟨hj_le, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
    exact ⟨hj_le, binomPmfBounds5To9DI_sound hn_pos hj_le hpl_v hpu_v hst.pl0 hst.pu1 hpl_m hpu_m hst.hp⟩
  have hb_all : ∀ j ≤ n, ∃ bjI, listGetOpt bPmf j = some bjI ∧ signBinomWeight n p j ≤ bjI.hi.toReal := by
    intro j hj
    have hget := listGetOpt_buildList0ToN_of_le
      (fun k => binomPmfBounds5To9DI n plU puU (DInterval.ofURat plU) (DInterval.ofURat puU) k) hj
    exact ⟨_, hget, (hbPmf_mem hget).2.2⟩
  have hsqn_m := sqrtN5To9I_mem hn5 hn9
  obtain ⟨hray_neg, hray_pos⟩ := checkOuterRays5To9DI_sound hP htab hn_pos hst.hp.2 hst.pu1 hpu_m
    s0uU.toReal_nonneg hs0u_m hst.hs₀.2 s1uU.toReal_nonneg hs1u_m hst.hs₁.2
    hhu_m hh_in.2 (ptDI_mem_self (sqrtN5To9I n).hi) hsqn_m.2 hrConst_le hb_all hray_eq
  refine
    { hn_eq := rfl
      hn5 := hn5
      hn9 := hn9
      pl_v := hpl_v
      pu_v := hpu_v
      pl0 := hst.pl0
      pu1 := hst.pu1
      pl_pos := hst.pl_pos
      ql_pos := hst.ql_pos
      pl_m := hpl_m
      pu_m := hpu_m
      pm_m := hpm_m
      qm_m := hqm_m
      ep_m := hep_m
      ql_m := hql_m
      qu_m := hqu_m
      v_lo_pos := hv_lo_pos
      v_hi_qtr := hv_hi_qtr
      v_all := hv_all
      hp := hst.hp
      s0_in := ⟨s0lU.toReal, s0uU.toReal, hst.s0l0, hs0l_m, hs0u_m, hst.hs₀⟩
      s1_in := ⟨s1lU.toReal, s1uU.toReal, hst.s1l0, hs1l_m, hs1u_m, hst.hs₁⟩
      s1m_m := ⟨(uratMidReduced s1lU s1uU).toReal, (uratMidReduced s1lU s1uU).toReal_nonneg, hs1m_m⟩
      hl_pos := hhl_pos
      hl_m := hhl_m
      hu_m := hhu_m
      h_in := hh_in
      sqn_m := hsqn_m
      o0_bounds := ⟨O₀, hO₀_nn, ho0_in.1, ho0_in.2, hout0⟩
      o1_bounds := ⟨O₁, hO₁_nn, ho1_in.1, ho1_in.2, hout1⟩
      a0_nn := ha0_nn
      a0Max_nn := ha0Max_nn
      a0Max_m := ptDI_mem_self a0MaxI.hi
      a0_in := ha0_in
      b0 := hst.b0
      a1_nn := ha1_nn
      a1Max_nn := ha1Max_nn
      a1Max_m := ptDI_mem_self a1MaxI.hi
      a1_in := ha1_in
      b1 := hst.b1
      rConst_pos := hrConst_pos
      rConst_le := hrConst_le
      rayNeg_sound := hray_neg
      rayPos_sound := hray_pos
      bPmf_mem := hbPmf_mem
      bPmf_lo_nn := fun hget => by
        dsimp only at hget
        obtain ⟨_, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
        have hpl_1 : URat.leVal plU ⟨1, 1⟩ = true := by
          unfold URat.leVal; rw [Nat.ble_eq]
          have hd : (0 : ℝ) < (plU.den : ℝ) := plU.den_pos_of_valid hpl_v
          have hle1 : (plU.num : ℝ) / (plU.den : ℝ) ≤ 1 := hst.hp.1.trans (hst.hp.2.trans hst.pu1)
          have hr : (plU.num : ℝ) * 1 ≤ 1 * (plU.den : ℝ) := by linarith [(div_le_one hd).mp hle1]
          exact_mod_cast hr
        have hpu_1 : URat.leVal puU ⟨1, 1⟩ = true := by
          unfold URat.leVal; rw [Nat.ble_eq]
          have hd : (0 : ℝ) < (puU.den : ℝ) := puU.den_pos_of_valid hpu_v
          have hle1 : (puU.num : ℝ) / (puU.den : ℝ) ≤ 1 := hst.pu1
          have hr : (puU.num : ℝ) * 1 ≤ 1 * (puU.den : ℝ) := by linarith [(div_le_one hd).mp hle1]
          exact_mod_cast hr
        exact binomPmfBounds5To9DI_lo_nonneg n _
          (ofURat_unitIntervalDI hpl_v hpl_1) (ofURat_unitIntervalDI hpu_v hpu_1)
      trap4D := ⟨w, vS0, vS1, vM0, vM1, H_rho_mu, H_def_mu, hw_nn, hw_sum,
        fun v => ⟨(hv_nn v).1, (hv_nn v).2, (hverts_mem v).1, (hverts_mem v).2.1,
          (hverts_mem v).2.2.1, (hverts_mem v).2.2.2⟩,
        hs0_eq, hs1_eq, hm0_eq, hm1_eq, hrVerts_le,
        fun hok v => by
          have hall := (Grid16.all_eq_true_iff _ rVertsLo).mp hok v
          exact hqtr_exact ▸ (SInt.blt_iff _ _).mp hall,
        hHrho_np, hHrho_le, hHdef_np, hHdef_le,
        fun {j} {vjV} hget => by
          dsimp only at hget
          obtain ⟨hj_le, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
          refine ⟨hj_le, fun v => ?_⟩
          rw [Grid16.get_map]
          exact DInterval.mem_add
            (DInterval.mem_mulNat (n.sub j) (hverts_mem v).1)
            (DInterval.mem_mulNat j (hverts_mem v).2.1),
        fun {j} {vmI} hget => by
          dsimp only at hget
          obtain ⟨hj_le, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
          refine ⟨hj_le, (n - j : ℕ) * (uratMidReduced s0lU s0uU).toReal + (j : ℝ) * (uratMidReduced s1lU s1uU).toReal, ?_, ?_⟩
          · have := (uratMidReduced s0lU s0uU).toReal_nonneg
            have := (uratMidReduced s1lU s1uU).toReal_nonneg
            positivity
          · exact DInterval.mem_add
              (DInterval.mem_mulNat (n.sub j) hs0m_m)
              (DInterval.mem_mulNat j hs1m_m),
        fun {j} {vh} hget => by
          dsimp only at hget
          obtain ⟨hj_le, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
          have hm : (n - j : ℕ) * s0uU.toReal + (j : ℝ) * s1uU.toReal ≤
              (DInterval.add (DInterval.mulNat (n.sub j) (DInterval.ofURat s0uU))
                (DInterval.mulNat j (DInterval.ofURat s1uU))).hi.toReal :=
            (DInterval.mem_add
              (DInterval.mem_mulNat (n.sub j) hs0u_m)
              (DInterval.mem_mulNat j hs1u_m)).2
          have hnn : 0 ≤ (n - j : ℕ) * s0uU.toReal + (j : ℝ) * s1uU.toReal := by
            have := s0uU.toReal_nonneg; have := s1uU.toReal_nonneg; positivity
          refine ⟨hj_le, hnn.trans hm, ?_⟩
          exact (add_le_add
            (mul_le_mul_of_nonneg_left hst.hs₀.2 (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hst.hs₁.2 (Nat.cast_nonneg _))).trans hm,
        fun {j} {m3J} hget => by
          dsimp only at hget
          obtain ⟨hj_le, rfl⟩ := eq_of_listGetOpt_buildList0ToN hget
          refine ⟨hj_le, fun v => ?_⟩
          rw [Grid16.get_map]
          exact DInterval.mem_add
            (DInterval.mem_mulNat (n.sub j) (hverts_mem v).2.2.1)
            (DInterval.mem_mulNat j (hverts_mem v).2.2.2),
        fun hget => by
          dsimp only at hget
          exact buildM4VertsHiListDI_sound (P := P)
            (a0MinI := a0MinI) (a0MaxPt := a0MaxPt) (a1MinI := a1MinI) (a1MaxPt := a1MaxPt)
            (o0lLo := o0lLo) (o0uHi := o0uHi) (o1lLo := o1lLo) (o1uHi := o1uHi)
            (ptDI_mem_self a0MaxI.hi) (ptDI_mem_self a1MaxI.hi)
            hw_nn hverts_mem (hW4_trap n) hget,
        fun hg1 hg2 => by
          dsimp only at hg1
          have ha1_hi : a₁ ≤ a1MaxI.hi.toReal := ha1_in.2
          exact buildMgf1TableDI_sound hP htab hn_pos
            (uratMidReduced s0lU s0uU).toReal_nonneg hs0m_m
            (uratMidReduced s1lU s1uU).toReal_nonneg hs1m_m
            ⟨o0uHi, rfl, ho0u_nn, hout0.mono fun u hu => by linarith [ho0_in.2]⟩
            ⟨a1MaxI.hi, rfl, ha1Max_nn, hst.b1.mono fun u hu => by linarith [ha1_hi]⟩
            hw_nn hw_sum hverts_mem hs0_eq hs1_eq hm0_eq hm1_eq hg1 hg2,
        fun hg1 hg2 => by
          dsimp only at hg1
          have ha0_hi : a₀ ≤ a0MaxI.hi.toReal := ha0_in.2
          have ha1_hi : a₁ ≤ a1MaxI.hi.toReal := ha1_in.2
          exact buildMgf2TableDI_sound hP htab hn_pos
            ⟨o0uHi, rfl, ho0u_nn, hout0.mono fun u hu => by linarith [ho0_in.2]⟩
            ⟨o1uHi, rfl, ho1u_nn, hout1.mono fun u hu => by linarith [ho1_in.2]⟩
            ⟨a0MaxI.hi, rfl, ha0Max_nn, hst.b0.mono fun u hu => by linarith [ha0_hi]⟩
            ⟨a1MaxI.hi, rfl, ha1Max_nn, hst.b1.mono fun u hu => by linarith [ha1_hi]⟩
            hw_nn hw_sum hv_nn hverts_mem hs0_eq hs1_eq hm0_eq hm1_eq hg1 hg2⟩ }

end BerryEsseen

end

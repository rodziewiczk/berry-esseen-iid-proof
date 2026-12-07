module

public import BerryEsseen.Certificates.FiveToNineCellCountPrepCerts

/-!
# Soundness of the Whole-Cell Count Certificate Tree Verifier for `n = 5..9` (`j:finite:numerical539`)

Proves end-to-end kernel soundness for `checkCellTree5To9`, `checkCellTree5To9_split_of_children`,
and `checkPanelBoxesCover5To9`:

1. **Base vector evaluators (`evalBaseVecCode0DI_sound`, `evalBaseVecCode1DI_sound`, `evalBaseVec5To9DI_sound`):**
   connect `evalBaseVec5To9DI` to `bernoulli_gaussian_monotone_le`, `bernoulli_gaussian_hm_taylor_le`,
   and `bernoulli_gaussian_mvt_s_affine_le`.
2. **Incoming candidate evaluator (`evalIncJVec5To9DI_sound`):**
   connects codes `0..14` to Chebyshev, Cantelli, Cantelli tangent (`cantelli_le_tangent`),
   quasiconcave cubic (`prob_commonNoiseSum_le_quasiconcave_cubic`), Bennett MGF (`mgf1Table`),
   and cubic-secant MGF (`mgf2Table`).
3. **Outgoing candidate evaluator (`evalOutVecLo5To9DI_sound`):**
   connects codes `0..22` to `0`, `prob_gt_ge_one_sub_of_le_neg`, `prob_commonNoiseSum_gt_ge_single_event`,
   `prob_commonNoiseSum_gt_ge_two_copies`, and `prob_gt_ge_outgoingQuartic`.
4. **Packed `uStream` decoder & Lagrangian vertex check (`verifyAllKUStream5To9DI_sound`):**
   connects `verifyULeaf5To9DI`, `verifyUStreamAux5To9DI`, and `verifyAllKUStream5To9DI` to
   `count_phase_shift_modes`, `whole_cell_lagrangian_count_lt`, and `threshold_rays_or_count_phase`.
5. **Recursive `CellTree5To9` soundness & subtree combiner (`checkCellTree5To9_sound`,
   `checkCellTree5To9_split_of_children`, `checkPanelBoxesCover5To9_sound`), plus corrupted-certificate
   negative controls.**
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Elementary `SInt` / `DInterval` & Probability Helpers -/

private theorem sint_nonneg_of_neg_false {s : SInt} (h : s.neg = false) : 0 ≤ s.toReal := by
  rcases s with ⟨neg, mag⟩
  subst h
  rw [sint_false_toReal]
  positivity

private theorem sint_neg_false_of_pos {s : SInt} (h : 0 < s.toReal) : s.neg = false := by
  rcases s with ⟨neg, mag⟩
  cases neg
  · rfl
  · exfalso
    rw [sint_true_toReal] at h
    have : 0 ≤ (mag : ℝ) / ((2 : ℝ) ^ 60) := by positivity
    linarith

private theorem divPos_lo_nonneg_of_nonneg {a b : DInterval}
    (hal : a.lo.neg = false) (hah : a.hi.neg = false) :
    0 ≤ (DInterval.divPos a b).lo.toReal := by
  refine sint_nonneg_of_neg_false ?_
  unfold DInterval.divPos DInterval.mul DInterval.invPos
  rw [hal, hah]

private theorem qcRmults5To9_valid {u : URat} (h : u ∈ qcRmults5To9) : u.valid = true := by
  unfold qcRmults5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  cases h

private theorem out1OfKBws5To9_spec {u : URat} (h : u ∈ out1OfKBws5To9) :
    u.valid = true ∧ 0 < u.toReal := by
  unfold out1OfKBws5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  cases h

private theorem out2OfKBws5To9_spec {u : URat} (h : u ∈ out2OfKBws5To9) :
    u.valid = true ∧ 0 < u.toReal := by
  unfold out2OfKBws5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨by decide, by norm_num [URat.toReal]⟩
  cases h

private theorem outQuarticAqs5To9_valid {u : URat} (h : u ∈ outQuarticAqs5To9) : u.valid = true := by
  unfold outQuarticAqs5To9 at h
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  rcases List.mem_cons.mp h with rfl | h; · decide
  cases h

/-- Chebyshev upper bound `P(W_j ≤ -d) ≤ E[W_j^2] / d^2` (`0 < d`, `j ≤ n`). -/
private theorem prob_commonNoiseSum_le_chebyshev
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀ : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hInt₁ : Integrable (fun x : ℝ => x ^ 2) ν₁)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {n j : ℕ} (hj : j ≤ n) {d : ℝ} (hd : 0 < d) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      ((n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂ν₀) + (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁)) / d ^ 2 := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω =>
    commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j
  have hW_lp : MemLp W 2 μ := by
    refine memLp_finsetSum Finset.univ fun i _ => ?_
    split
    · exact (memLp_two_iff_integrable_sq
        (measurable_snd.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        ((Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₁)
    · exact (memLp_two_iff_integrable_sq
        (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        ((Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀)
  let E : Set (Fin n → ℝ × ℝ) := {ω | W ω ≤ -d}
  have hE_meas : MeasurableSet E := measurableSet_le hWm measurable_const
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  rw [le_div_iff₀ hd2_pos]
  have hpt : ∀ ω, E.indicator (fun _ => d ^ 2) ω ≤ W ω ^ 2 := fun ω => by
    by_cases hmem : ω ∈ E
    · rw [indicator_of_mem hmem]
      have hle : d ≤ -W ω := by simp only [E, mem_ofPred_eq] at hmem; linarith
      calc
        d ^ 2 ≤ (-W ω) ^ 2 := pow_le_pow_left₀ hd.le hle 2
        _ = W ω ^ 2 := by ring
    · rw [indicator_of_notMem hmem]
      exact sq_nonneg _
  have hm := integral_mono ((integrable_const (d ^ 2)).indicator hE_meas) hW_lp.integrable_sq hpt
  rw [integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, Mixture.commonNoiseSum_second_moment ν₀ ν₁ hInt₀ hInt₁ hMean₀ hMean₁ n j hj] at hm
  exact hm

/-- Finite Jensen inequality for `concaveF2` over `Fin 4 × Fin 4` (`w ≥ 0`, `∑ w = 1`). -/
private theorem concaveF2_sum_le {w q : Fin 4 × Fin 4 → ℝ}
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1) :
    (∑ v : Fin 4 × Fin 4, w v * concaveF2 (q v)) ≤ concaveF2 (∑ v : Fin 4 × Fin 4, w v * q v) := by
  have hconc : ConcaveOn ℝ univ concaveF2 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have ha1 : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    rw [ha1]
    exact concaveF2_properties.2.1 hb hb1
  simpa [smul_eq_mul] using
    hconc.le_map_sum (t := Finset.univ) (w := w) (p := q)
      (fun v _ => hw_nn v) hw_sum (fun v _ => mem_univ _)

/-- Outward pruning soundness (`pruneOutward` leaf of `checkCellTree5To9Aux`). -/
private theorem pruneOutward_false {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ} {st : RefineState5To9}
    (hst : ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st)
    (hok :
      (let rI := DInterval.ofURat st.rUrat
       let o0uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.plI).hi
       let o1uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.qlI).hi
       SInt.blt o0uHi SInt.zero || SInt.blt o1uHi SInt.zero ||
       SInt.blt (DInterval.mul (ptDI o0uHi) (DInterval.ofURat st.a0MaxU)).hi st.s0lI.lo ||
       SInt.blt (DInterval.mul (ptDI o1uHi) (DInterval.ofURat st.a1MaxU)).hi st.s1lI.lo) = true) :
    False := by
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set h := signScaleH P
  set R := st.rUrat.toReal
  set rI := DInterval.ofURat st.rUrat
  set o0uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.plI).hi
  set o1uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.qlI).hi
  have hr_m := DInterval.mem_ofURat hst.r_v
  have hr_nn : 0 ≤ R := st.rUrat.toReal_nonneg
  have hh_pos : 0 < h := signScaleH_pos hP
  have hhu_m : st.huPt.mem st.huPt.hi.toReal := ⟨by rw [hst.hu_eq], le_rfl⟩
  have hhr_le : h * R ≤ st.huPt.hi.toReal * R :=
    mul_le_mul_of_nonneg_right hst.h_in.2 hr_nn
  have ho0_ge : h * R - p ≤ o0uHi.toReal := by
    have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hst.pl_m).2
    linarith [hst.hp.1]
  have ho1_ge : h * R - q ≤ o1uHi.toReal := by
    have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hst.ql_m).2
    dsimp [q]
    linarith [hst.hp.2]
  -- Exact sign-noise bounds without `max 0` show `0 ≤ h * R - p` and `0 ≤ h * R - q`:
  set d := Mixture.signGap P
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hae_comp : ∀ (S : Set ℝ) {Q : ℝ → Prop}, P S ≠ 0 →
      (∀ᵐ x ∂(P : Measure ℝ).restrict S, Q x) →
      ∀ᵐ x ∂(Mixture.partitionComponent P S : Measure ℝ), Q x := by
    intro S Q hne hrest
    rw [ae_iff] at hrest ⊢
    have hsmul := congrArg (fun μ : Measure ℝ => μ {x | ¬ Q x})
      (Mixture.mass_smul_partitionComponent P S)
    simp only [Measure.smul_apply] at hsmul
    rw [hrest] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left hne
  have hae_u0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, -(h * R - p) ≤ u := by
    unfold Mixture.negativeSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hae_comp (Ioi 0)ᶜ hq_ne (ae_restrict_of_ae hst.supp)] with x hx
    have hx_lo : -R ≤ x := (abs_le.mp hx).1
    rw [hc_eq]
    have hdiv : (x - -d * p) / d = h * x + p := by
      dsimp [h, d]; unfold signScaleH; field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    linarith [mul_le_mul_of_nonneg_left hx_lo hh_pos.le]
  have hae_u1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ h * R - q := by
    unfold Mixture.positiveSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Iic]
    filter_upwards [hae_comp (Ioi 0) hp_ne (ae_restrict_of_ae hst.supp)] with x hx
    have hx_hi : x ≤ R := (abs_le.mp hx).2
    rw [hc_eq]
    have hdiv : (x - (-d * p + d)) / d = h * x - q := by
      dsimp [h, d, q]; unfold signScaleH; field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    linarith [mul_le_mul_of_nonneg_left hx_hi hh_pos.le]
  have hu0_int := integrable_id_of_integrable_sq (Mixture.signNoises_integrable_sq hP).1
  have hu1_int := integrable_id_of_integrable_sq (Mixture.signNoises_integrable_sq hP).2
  have ho0_raw_nn : 0 ≤ h * R - p := by
    have hm := integral_mono_ae (integrable_const _) hu0_int hae_u0
    rw [integral_const, probReal_univ, one_smul, (Mixture.signNoises_centered hP).1] at hm
    linarith
  have ho1_raw_nn : 0 ≤ h * R - q := by
    have hm := integral_mono_ae hu1_int (integrable_const _) hae_u1
    rw [integral_const, probReal_univ, one_smul, (Mixture.signNoises_centered hP).2] at hm
    linarith
  have ho0u_nn : 0 ≤ o0uHi.toReal := ho0_raw_nn.trans ho0_ge
  have ho1u_nn : 0 ≤ o1uHi.toReal := ho1_raw_nn.trans ho1_ge
  have ha0_nn : 0 ≤ a₀ := st.a0MinU.toReal_nonneg.trans hst.a0_in.1
  have ha1_nn : 0 ≤ a₁ := st.a1MinU.toReal_nonneg.trans hst.a1_in.1
  -- Bhatia-Davis `E[U^2] ≤ B * A` for centered `U ∈ [-B, A]`:
  have hvar_bd : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] {B A : ℝ},
      Integrable (fun x : ℝ => x ^ 2) ν → (∫ x : ℝ, x ∂ν) = 0 →
      (∀ᵐ u ∂ν, -B ≤ u ∧ u ≤ A) → (∫ x : ℝ, x ^ 2 ∂ν) ≤ B * A := by
    intro ν _ B A hsq hmean hbdd
    have hid := integrable_id_of_integrable_sq hsq
    have hae_prod : ∀ᵐ u ∂ν, u ^ 2 + (B - A) * u - B * A ≤ 0 := by
      filter_upwards [hbdd] with u hu
      have : u ^ 2 + (B - A) * u - B * A = -(u + B) * (A - u) := by ring
      rw [this]
      nlinarith [hu.1, hu.2]
    have hint_lhs : Integrable (fun u : ℝ => u ^ 2 + (B - A) * u - B * A) ν :=
      (hsq.add (hid.const_mul (B - A))).sub (integrable_const (B * A))
    have hm := integral_mono_ae hint_lhs (integrable_const (0 : ℝ)) hae_prod
    have hadd1 := integral_sub (hsq.add (hid.const_mul (B - A))) (integrable_const (B * A))
    have hadd2 := integral_add hsq (hid.const_mul (B - A))
    simp only [Pi.add_apply] at hadd1 hadd2 hm
    rw [hadd1, hadd2, integral_const_mul, hmean, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul, integral_const, smul_zero] at hm
    linarith
  have hs0_le : s0l ≤ o0uHi.toReal * st.a0MaxU.toReal := by
    have h1 := hvar_bd (Mixture.negativeSignNoise P) (Mixture.signNoises_integrable_sq hP).1
      (Mixture.signNoises_centered hP).1 (hae_u0.and hst.b0)
    have h2 : (h * R - p) * a₀ ≤ o0uHi.toReal * st.a0MaxU.toReal :=
      mul_le_mul ho0_ge hst.a0_in.2 ha0_nn ho0u_nn
    exact hst.hs₀.1.trans (h1.trans h2)
  have hs1_le : s1l ≤ o1uHi.toReal * st.a1MaxU.toReal := by
    have h1 := hvar_bd (Mixture.positiveSignNoise P) (Mixture.signNoises_integrable_sq hP).2
      (Mixture.signNoises_centered hP).2 (hst.b1.and hae_u1)
    have h2 : a₁ * (h * R - q) ≤ o1uHi.toReal * st.a1MaxU.toReal := by
      rw [mul_comm]
      exact mul_le_mul ho1_ge hst.a1_in.2 ha1_nn ho1u_nn
    exact hst.hs₁.1.trans (h1.trans h2)
  dsimp only at hok
  simp only [Bool.or_eq_true, SInt.blt_iff, SInt.toReal_zero] at hok
  rcases hok with ((h1 | h2) | h3) | h4
  · linarith
  · linarith
  · have hm := (DInterval.mem_mul (ptDI_mem_self o0uHi) (DInterval.mem_ofURat hst.a0Max_v)).2
    linarith [hst.s0l_m.1, hm, hs0_le]
  · have hm := (DInterval.mem_mul (ptDI_mem_self o1uHi) (DInterval.mem_ofURat hst.a1Max_v)).2
    linarith [hst.s1l_m.1, hm, hs1_le]

/-! ## 2. Base Vector Soundness (`evalBaseVecCode0DI`, `evalBaseVecCode1DI`, `evalBaseVec5To9DI`) -/

private theorem evalBaseVecCode0DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n ke : Nat} {a₀ a₁ u_l u : ℝ} {pre : CellCountPrecompDI} {ulI : DInterval} {bvec : Grid16 SInt}
    {w : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hul_m : ulI.mem u_l) (hu : u_l ≤ u)
    (h : evalBaseVecCode0DI tTree node512 pre ke ulI = some bvec) :
    (∑ j ∈ Finset.range (ke + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((ke : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      ∑ v : Fin 4 × Fin 4, w v * (bvec.get v).toReal := by
  unfold evalBaseVecCode0DI at h
  rw [hpre.hn_eq] at h
  obtain ⟨hdenM_g, h1⟩ := guard_cond_eq_some h; clear h
  simp only [Bool.and_eq_true] at hdenM_g
  rcases hdenM_g with ⟨hdenM_pg, _⟩
  have hn_pos : 0 < n := by linarith [hpre.hn5]
  have hn_sqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set h_sc := signScaleH P
  have hh_pos : 0 < h_sc := signScaleH_pos hP
  -- 1. Prove `monoHi` upper-bounds the target difference:
  set numLo := DInterval.sub (DInterval.add (DInterval.ofNat ke) ulI) (DInterval.mulNat n pre.puI)
  set denM := DInterval.mul pre.sqnI (if numLo.lo.neg then pre.hlPt else pre.huPt)
  set monoHi := SInt.sub (binomCdfHi5To9DI n pre.plI ke)
    (gaussCDFLoFastDI tTree node512 (divIccPosDI numLo denM).lo)
  have hnum_lo_m : numLo.mem ((ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal) :=
    DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat ke) hul_m)
      (by simpa using DInterval.mem_mulNat n hpre.pu_m)
  have hnum_le_z : (ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal ≤ (ke : ℝ) + u - (n : ℝ) * p := by
    have : (n : ℝ) * p ≤ (n : ℝ) * pre.puU.toReal :=
      mul_le_mul_of_nonneg_left hpre.hp.2 (Nat.cast_nonneg n)
    linarith
  have hxLoM_le : (divIccPosDI numLo denM).lo.toReal ≤
      ((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h_sc) := by
    by_cases hneg_b : numLo.lo.neg = true
    · have hdM_eq : denM = DInterval.mul pre.sqnI pre.hlPt := by simp [denM, hneg_b]
      have hdM_m : denM.mem (Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal) := by
        rw [hdM_eq]; exact DInterval.mem_mul hpre.sqn_m hpre.hl_m
      rcases lt_or_ge ((ke : ℝ) + u - (n : ℝ) * p) 0 with hz_neg | hz_nn
      · have hq1 := (mem_divIccPosDI hdenM_pg hnum_lo_m hdM_m).1
        have hq2 : ((ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal) / (Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal) ≤
            ((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal) :=
          div_le_div_of_nonneg_right hnum_le_z (mul_pos hn_sqrt hpre.hl_pos).le
        have hq3 : ((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal) ≤
            ((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h_sc) := by
          rw [div_le_div_iff₀ (mul_pos hn_sqrt hpre.hl_pos) (mul_pos hn_sqrt hh_pos)]
          have : Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal ≤ Real.sqrt (n : ℝ) * h_sc :=
            mul_le_mul_of_nonneg_left hpre.h_in.1 hn_sqrt.le
          nlinarith
        exact hq1.trans (hq2.trans hq3)
      · have hlo_m : numLo.mem numLo.lo.toReal := ⟨le_rfl, hnum_lo_m.1.trans hnum_lo_m.2⟩
        have hlo_np : numLo.lo.toReal ≤ 0 := by
          rcases hlo : numLo.lo with ⟨ng, mg⟩
          rw [hlo] at hneg_b; dsimp at hneg_b; subst hneg_b
          rw [sint_true_toReal]
          have hmg_nn : 0 ≤ (mg : ℝ) / ((2 : ℝ) ^ 60) := by positivity
          linarith
        have hq1 := (mem_divIccPosDI hdenM_pg hlo_m hdM_m).1
        have hq2 : numLo.lo.toReal / (Real.sqrt (n : ℝ) * pre.hlPt.lo.toReal) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hlo_np (mul_pos hn_sqrt hpre.hl_pos).le
        exact (hq1.trans hq2).trans (div_nonneg hz_nn (mul_pos hn_sqrt hh_pos).le)
    · have hneg_f := Bool.eq_false_iff.mpr hneg_b
      have hdM_eq : denM = DInterval.mul pre.sqnI pre.huPt := by simp [denM, hneg_f]
      have hdM_m : denM.mem (Real.sqrt (n : ℝ) * pre.huPt.hi.toReal) := by
        rw [hdM_eq]; exact DInterval.mem_mul hpre.sqn_m hpre.hu_m
      have hlo_nn : 0 ≤ (ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal :=
        (sint_nonneg_of_neg_false hneg_f).trans hnum_lo_m.1
      have hhu_pos : 0 < pre.huPt.hi.toReal := (hpre.hl_pos.trans_le hpre.h_in.1).trans_le hpre.h_in.2
      have hq1 := (mem_divIccPosDI hdenM_pg hnum_lo_m hdM_m).1
      have hq2 : ((ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal) / (Real.sqrt (n : ℝ) * pre.huPt.hi.toReal) ≤
          ((ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal) / (Real.sqrt (n : ℝ) * h_sc) :=
        div_le_div_of_nonneg_left hlo_nn (mul_pos hn_sqrt hh_pos)
          (mul_le_mul_of_nonneg_left hpre.h_in.2 hn_sqrt.le)
      have hq3 : ((ke : ℝ) + u_l - (n : ℝ) * pre.puU.toReal) / (Real.sqrt (n : ℝ) * h_sc) ≤
          ((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h_sc) :=
        div_le_div_of_nonneg_right hnum_le_z (mul_pos hn_sqrt hh_pos).le
      exact hq1.trans (hq2.trans hq3)
  have hmono_le :
      (∑ j ∈ Finset.range (ke + 1), signBinomWeight n p j) -
        gaussianCDF (((ke : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h_sc)) ≤ monoHi.toReal := by
    have hB_anti := signBinomCDF_antitoneOn n ke
      ⟨hpre.pl0, hpre.hp.1.trans (hpre.hp.2.trans hpre.pu1)⟩
      ⟨hpre.pl0.trans hpre.hp.1, hpre.hp.2.trans hpre.pu1⟩ hpre.hp.1
    have hB_hi := binomCdfHi5To9DI_sound n hpre.pl_m ke
    have hPhi_lo' := gaussCDFLoFastDI_le htab hxLoM_le
    dsimp [monoHi]; rw [SInt.toReal_sub]
    linarith [hB_anti, hB_hi, hPhi_lo']
  have hconst_sum : ∀ (c : SInt), (∑ v : Fin 4 × Fin 4, w v * ((Grid16.const c).get v).toReal) = c.toReal := by
    intro c; simp only [Grid16.get_const, ← Finset.sum_mul, hw_sum, one_mul]
  by_cases hnk : Nat.ble n ke = true
  · simp only [hnk, ↓reduceIte, forceHighSInt_eq, Option.some.injEq] at h1
    subst h1; rw [hconst_sum]; exact hmono_le
  · have hnk_f := Bool.eq_false_iff.mpr hnk
    have hke_lt : ke < n := by
      by_contra hge; exact hnk (Nat.ble_eq.mpr (not_lt.mp hge))
    simp only [hnk_f, Bool.false_eq_true, ↓reduceIte] at h1
    by_cases hg_tay :
        ((DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2).posGuard &&
         (DInterval.mul pre.sqnI (DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2)).posGuard &&
         SInt.ble (DInterval.mul pre.sqnI (DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2)).lo
           (DInterval.mul pre.sqnI (DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2)).hi &&
         (DInterval.sq (DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2)).posGuard &&
         (DInterval.mul (ptDI pre.sqnI.lo)
           (DInterval.mul pre.hlPt (DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2))).posGuard) = true
    · simp only [hg_tay, ↓reduceIte, forceHighSInt_eq, Option.some.injEq] at h1
      subst h1
      rw [hconst_sum, SInt.toReal_min]
      refine le_min hmono_le ?_
      simp only [Bool.and_eq_true] at hg_tay
      rcases hg_tay with ⟨⟨⟨⟨hhm_pg, hsqnHm_pg⟩, _⟩, hhm2_pg⟩, hdenH_pg⟩
      set h_l := pre.hlPt.lo.toReal
      set h_u := pre.huPt.hi.toReal
      set h_m := (h_l + h_u) / 2
      set e_h := (h_u - h_l) / 2
      set p_m := (pre.plU.toReal + pre.puU.toReal) / 2
      set e_p := (pre.puU.toReal - pre.plU.toReal) / 2
      set hmI := DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2
      set ehI := DInterval.divNat (DInterval.sub pre.huPt pre.hlPt) 2
      have hhm_m : hmI.mem h_m :=
        DInterval.mem_divNat (DInterval.mem_add hpre.hl_m hpre.hu_m) (by decide : 0 < 2)
      have heh_m : ehI.mem e_h :=
        DInterval.mem_divNat (DInterval.mem_sub hpre.hu_m hpre.hl_m) (by decide : 0 < 2)
      have hsqnHm_m := DInterval.mem_mul hpre.sqn_m hhm_m
      have hhm2_m := DInterval.mem_sq hhm_m
      set numM := DInterval.sub (DInterval.add (DInterval.ofNat ke) ulI) (DInterval.mulNat n pre.pmI)
      set num_m := (ke : ℝ) + u_l - (n : ℝ) * p_m
      have hnumM_m : numM.mem num_m :=
        DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat ke) hul_m)
          (by simpa using DInterval.mem_mulNat n hpre.pm_m)
      set x_m := num_m / (Real.sqrt (n : ℝ) * h_m)
      have hxm_m := mem_divIccPosDI hsqnHm_pg hnumM_m hsqnHm_m
      have hgm_hi :
          (∑ j ∈ Finset.range (ke + 1), signBinomWeight n p_m j) - gaussianCDF x_m ≤
            (SInt.sub (binomCdfHi5To9DI n pre.pmI ke)
              (gaussCDFLoFastDI tTree node512 (divIccPosDI numM (DInterval.mul pre.sqnI hmI)).lo)).toReal := by
        rw [SInt.toReal_sub]
        linarith [binomCdfHi5To9DI_sound n hpre.pm_m ke, gaussCDFLoFastDI_le htab hxm_m.1]
      have hdBkM_m : (DInterval.neg (DInterval.mulNat n (binomTerm5To9DI (Nat.sub n 1) pre.pmI ke))).mem
          (-(n : ℝ) * signBinomWeight (n - 1) p_m ke) := by
        simpa [neg_mul] using DInterval.mem_neg
          (DInterval.mem_mulNat n (binomTerm5To9DI_sound (Nat.sub n 1) hpre.pm_m ke))
      have hxm_abs := mem_diAbs5To9 hxm_m
      have hpdf_m := mem_gaussPDFAbsFastDI htab
        (max_le (abs_nonneg _) hxm_abs.1) (hxm_abs.2.trans (le_max_right 0 _))
      have hgpM_m :
          (DInterval.add (DInterval.neg (DInterval.mulNat n (binomTerm5To9DI (Nat.sub n 1) pre.pmI ke)))
            (DInterval.mul (DInterval.divPos pre.sqnI hmI)
              (gaussPDFAbsFastDI tTree node512 (diAbs5To9 (divIccPosDI numM (DInterval.mul pre.sqnI hmI))).lo
                (diAbs5To9 (divIccPosDI numM (DInterval.mul pre.sqnI hmI))).hi))).mem
          (-(n : ℝ) * signBinomWeight (n - 1) p_m ke +
            (Real.sqrt (n : ℝ) / h_m) * gaussianPDFReal 0 1 x_m) :=
        DInterval.mem_add hdBkM_m
          (DInterval.mem_mul (DInterval.mem_divPos hhm_pg hpre.sqn_m hhm_m) hpdf_m)
      have hlin_hi := (DInterval.mem_mul (mem_diAbs5To9 hgpM_m) hpre.ep_m).2
      have hnn1_cast : ((Nat.mul n (Nat.sub n 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        change ((n * (n - 1) : ℕ) : ℝ) = _; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hg2_m : (DInterval.add (DInterval.ofNat (Nat.mul n (Nat.sub n 1)))
          (DInterval.mul (DInterval.divPos (DInterval.ofNat n) (DInterval.sq hmI)) phi1Hi5To9I)).mem
          ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * phi1Hi5To9I.lo.toReal) := by
        have hofn : (DInterval.ofNat (Nat.mul n (Nat.sub n 1))).mem ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [← hnn1_cast]
          exact DInterval.mem_ofNat (Nat.mul n (Nat.sub n 1))
        exact DInterval.mem_add hofn
          (DInterval.mem_mul (DInterval.mem_divPos hhm2_pg (DInterval.mem_ofNat n) hhm2_m) phi1Hi5To9I_mem_self)
      have hquad_hi :
          (1 / 2 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * phi1Hi5To9I.lo.toReal) * e_p ^ 2 ≤
            (DInterval.divNat
              (DInterval.mul (DInterval.add (DInterval.ofNat (Nat.mul n (Nat.sub n 1)))
                (DInterval.mul (DInterval.divPos (DInterval.ofNat n) (DInterval.sq hmI)) phi1Hi5To9I))
                (DInterval.sq pre.epI)) 2).hi.toReal := by
        have hm := (DInterval.mem_divNat (DInterval.mem_mul hg2_m (DInterval.mem_sq hpre.ep_m)) (by decide : 0 < 2)).2
        have hrew : ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * phi1Hi5To9I.lo.toReal) *
            ((pre.puU.toReal - pre.plU.toReal) / 2) ^ 2 / ((2 : ℕ) : ℝ) =
            (1 / 2 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * phi1Hi5To9I.lo.toReal) * e_p ^ 2 := by
          dsimp [e_p]; norm_num; ring
        rwa [hrew] at hm
      have hhPen_hi :
          phi0Hi5To9I.lo.toReal * (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) ≤
            (DInterval.divPos
              (DInterval.mul phi0Hi5To9I (DInterval.mul (DInterval.add (diAbs5To9 numM) (DInterval.mulNat n pre.epI)) ehI))
              (DInterval.mul (ptDI pre.sqnI.lo) (DInterval.mul pre.hlPt hmI))).hi.toReal := by
        have hep_nn : 0 ≤ e_p := by dsimp [e_p]; linarith [hpre.hp.1, hpre.hp.2]
        have heh_nn : 0 ≤ e_h := by dsimp [e_h]; linarith [hpre.h_in.1, hpre.h_in.2]
        have hhm_pos : 0 < h_m := by dsimp [h_m]; linarith [hpre.hl_pos, hpre.h_in.1, hpre.h_in.2]
        have hφ0_nn : 0 ≤ phi0Hi5To9I.lo.toReal := (gaussianPDFReal_nonneg 0 1 0).trans phi0Hi5To9I_lo_ge
        have hnum_nn : 0 ≤ phi0Hi5To9I.lo.toReal * (|num_m| + (n : ℝ) * e_p) * e_h := by positivity
        have hden_m := DInterval.mem_mul (ptDI_mem_self pre.sqnI.lo) (DInterval.mem_mul hpre.hl_m hhm_m)
        have hden_pos : 0 < pre.sqnI.lo.toReal * (h_l * h_m) :=
          ((DInterval.posGuard_iff _).mp hdenH_pg).trans_le hden_m.1
        have hden_le : pre.sqnI.lo.toReal * (h_l * h_m) ≤ Real.sqrt (n : ℝ) * h_l * h_m := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hpre.sqn_m.1 (mul_pos hpre.hl_pos hhm_pos).le
        have hq1 : phi0Hi5To9I.lo.toReal * (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) ≤
            (phi0Hi5To9I.lo.toReal * ((|num_m| + (n : ℝ) * e_p) * e_h)) / (pre.sqnI.lo.toReal * (h_l * h_m)) := by
          rw [show phi0Hi5To9I.lo.toReal * ((|num_m| + (n : ℝ) * e_p) * e_h) =
            phi0Hi5To9I.lo.toReal * (|num_m| + (n : ℝ) * e_p) * e_h by ring]
          exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
        have hnum_m := DInterval.mem_mul phi0Hi5To9I_mem_self
          (DInterval.mem_mul (DInterval.mem_add (mem_diAbs5To9 hnumM_m)
            (DInterval.mem_mulNat n hpre.ep_m)) heh_m)
        exact hq1.trans (DInterval.mem_divPos hdenH_pg hnum_m hden_m).2
      have htaylor := bernoulli_gaussian_hm_taylor_le hn_pos hke_lt
        hpre.pl0 hpre.pu1 hpre.hp hpre.hl_pos hpre.h_in hu phi0Hi5To9I_lo_ge phi1Hi5To9I_lo_ge
      dsimp only at htaylor
      simp only [SInt.toReal_add]
      dsimp only [p, h_sc, h_l, h_u, h_m, e_h, p_m, e_p, num_m, x_m] at hgm_hi hlin_hi hquad_hi hhPen_hi ⊢
      linarith [htaylor, hgm_hi, hlin_hi, hquad_hi, hhPen_hi]
    · have hg_tay_f := Bool.eq_false_iff.mpr hg_tay
      simp only [hg_tay_f, Bool.false_eq_true, ↓reduceIte, forceHighSInt_eq, Option.some.injEq] at h1
      subst h1; rw [hconst_sum]; exact hmono_le

private theorem evalBaseVecCode1DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n ke : Nat} {a₀ a₁ u_l u : ℝ} {pre : CellCountPrecompDI} {ulI : DInterval} {bvec : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v ∧
      (pre.verts.get v).s0.mem (vS0 v) ∧ (pre.verts.get v).s1.mem (vS1 v) ∧
      (pre.verts.get v).m0.mem (vM0 v) ∧ (pre.verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hul_m : ulI.mem u_l) (hu : u_l ≤ u)
    (h : evalBaseVecCode1DI tTree node512 pre ke ulI = some bvec) :
    (∑ j ∈ Finset.range (ke + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((ke : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      ∑ v : Fin 4 × Fin 4, w v * (bvec.get v).toReal := by
  unfold evalBaseVecCode1DI at h
  rw [hpre.hn_eq] at h
  obtain ⟨hg1, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨sqVm, hsqVm_eq, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨sqVl, hsqVl_eq, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  obtain ⟨sqVI, hsqVI_eq, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
  rw [sqrtCheckedFast5To9_eq] at hsqVm_eq hsqVl_eq hsqVI_eq
  obtain ⟨hg2, h5⟩ := guard_cond_eq_some h4; clear h4
  simp only [Grid16.forceSInt_eq, Option.some.injEq] at h5
  simp only [Bool.and_eq_true] at hg1 hg2
  rcases hg1 with ⟨⟨⟨_, _⟩, _⟩, hsqn_pg⟩
  rcases hg2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqVm_pg, hsqVl_pg⟩, hsqVI_pg⟩, hdenSc_pg⟩,
    hsqnVm_pg⟩, _⟩, hsqnVI_pg⟩, _⟩, hv32I_pg⟩, _⟩, _⟩
  have hn_pos : 0 < n := by linarith [hpre.hn5]
  have hnm1_pos : 0 < n - 1 := by have := hpre.hn5; omega
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set p_l := pre.plU.toReal
  set p_u := pre.puU.toReal
  set p_m := (p_l + p_u) / 2
  set e_p := (p_u - p_l) / 2
  set v_m := p_m * (1 - p_m)
  set v_l := pre.vI.lo.toReal
  set kEff := Nat.min ke n
  have hpu_lt1 : p_u < 1 := by linarith [hpre.ql_pos]
  have hs0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hs1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hvm_m : (DInterval.mul pre.pmI pre.qmI).mem v_m := DInterval.mem_mul hpre.pm_m hpre.qm_m
  have hsqVm_m := DInterval.mem_sqrtChecked hsqVm_eq hvm_m
  have hsqVl_m := DInterval.mem_sqrtChecked hsqVl_eq (ptDI_mem_self pre.vI.lo)
  have hdenSc_m : (DInterval.mulNat 2 (DInterval.mul (ptDI pre.vI.lo) sqVl)).mem (2 * (v_l * Real.sqrt v_l)) :=
    DInterval.mem_mulNat 2 (DInterval.mem_mul (ptDI_mem_self pre.vI.lo) hsqVl_m)
  have hsqnVm_m := DInterval.mem_mul hpre.sqn_m hsqVm_m
  set zmI := DInterval.sub (DInterval.add (DInterval.ofNat kEff) ulI) (DInterval.mulNat n pre.pmI)
  set z_m := (kEff : ℝ) + u_l - (n : ℝ) * p_m
  have hzm_m : zmI.mem z_m :=
    DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat kEff) hul_m)
      (DInterval.mem_mulNat n hpre.pm_m)
  have habsZ_m : (DInterval.add (diAbs5To9 zmI) (DInterval.mulNat n pre.epI)).mem (|z_m| + (n : ℝ) * e_p) :=
    DInterval.mem_add (mem_diAbs5To9 hzm_m) (DInterval.mem_mulNat n hpre.ep_m)
  have hsqn_lo_pos : 0 < pre.sqnI.lo.toReal := (DInterval.posGuard_iff pre.sqnI).mp hsqn_pg
  have hsqnLoPt_pg : (ptDI pre.sqnI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hsqn_lo_pos
  have habsZ_div_m := DInterval.mem_divPos hsqnLoPt_pg habsZ_m (ptDI_mem_self pre.sqnI.lo)
  have habsZ_div_hi : (|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ) ≤
      ((|z_m| + (n : ℝ) * e_p) / pre.sqnI.lo.toReal) := by
    have hep_nn : 0 ≤ e_p := by dsimp [e_p]; linarith [hpre.hp.1, hpre.hp.2]
    have hnum_nn : 0 ≤ |z_m| + (n : ℝ) * e_p := by positivity
    exact div_le_div_of_nonneg_left hnum_nn hsqn_lo_pos hpre.sqn_m.1
  set φ₀_hi := phi0Hi5To9I.lo.toReal
  have hφ0_nn : 0 ≤ φ₀_hi := (gaussianPDFReal_nonneg 0 1 0).trans phi0Hi5To9I_lo_ge
  set sCoeffHi := (DInterval.divPos
    (DInterval.mul phi0Hi5To9I (DInterval.divPos (DInterval.add (diAbs5To9 zmI) (DInterval.mulNat n pre.epI))
      (ptDI pre.sqnI.lo)))
    (DInterval.mulNat 2 (DInterval.mul (ptDI pre.vI.lo) sqVl))).hi
  set s_coeff := φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) / (2 * (v_l * Real.sqrt v_l))
  have hsCoeff_le : s_coeff ≤ sCoeffHi.toReal := by
    have hnum_le : φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) ≤
        φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / pre.sqnI.lo.toReal) :=
      mul_le_mul_of_nonneg_left habsZ_div_hi hφ0_nn
    have hm := (DInterval.mem_divPos hdenSc_pg
      (DInterval.mem_mul phi0Hi5To9I_mem_self habsZ_div_m) hdenSc_m).2
    have hden_pos : 0 < 2 * (v_l * Real.sqrt v_l) := by
      have := hpre.v_lo_pos; positivity
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hm
  have hcs0_le : (1 - p_l) * s_coeff ≤ (DInterval.mul pre.quI (ptDI sCoeffHi)).hi.toReal := by
    have hqu_nn : 0 ≤ 1 - p_l := by linarith [hpre.hp.1, hpre.hp.2, hpre.pu1]
    exact (mul_le_mul_of_nonneg_left hsCoeff_le hqu_nn).trans
      (DInterval.mem_mul hpre.qu_m (ptDI_mem_self sCoeffHi)).2
  have hcs1_le : p_u * s_coeff ≤ (DInterval.mul pre.puI (ptDI sCoeffHi)).hi.toReal := by
    have hpu_nn : 0 ≤ p_u := hpre.pl0.trans (hpre.hp.1.trans hpre.hp.2)
    exact (mul_le_mul_of_nonneg_left hsCoeff_le hpu_nn).trans
      (DInterval.mem_mul hpre.pu_m (ptDI_mem_self sCoeffHi)).2
  -- Midpoint `gmHi`:
  have hxm_m := mem_divIccPosDI hsqnVm_pg hzm_m hsqnVm_m
  have hgm_le :
      (∑ j ∈ Finset.range (kEff + 1), signBinomWeight n p_m j) -
        gaussianCDF (z_m / (Real.sqrt (n : ℝ) * Real.sqrt v_m)) ≤
      (SInt.sub (binomCdfHi5To9DI n pre.pmI kEff) (gaussCDFLoFastDI tTree node512 (divIccPosDI zmI (DInterval.mul pre.sqnI sqVm)).lo)).toReal := by
    rw [SInt.toReal_sub]
    linarith [binomCdfHi5To9DI_sound n hpre.pm_m kEff, gaussCDFLoFastDI_le htab hxm_m.1]
  -- Derivative box bound `gpHi` over `x ∈ Icc p_l p_u`:
  set pBoxI : DInterval := ⟨pre.plI.lo, pre.puI.hi⟩
  set zxI := DInterval.sub (DInterval.add (DInterval.ofNat kEff) ulI) (DInterval.mulNat n pBoxI)
  set xArgI := divIccPosDI zxI (DInterval.mul pre.sqnI sqVI)
  set dpsiI := divIccPosDI (DInterval.sub pBoxI (DInterval.ofURat ⟨1, 2⟩)) (DInterval.mul pre.vI sqVI)
  set dxI := divIccPosDI
    (DInterval.add (DInterval.neg (DInterval.divPos (DInterval.ofNat n) sqVI)) (DInterval.mul zxI dpsiI))
    pre.sqnI
  set xaAbs := diAbs5To9 xArgI
  set pdfI := gaussPDFAbsFastDI tTree node512 xaAbs.lo xaAbs.hi
  set dBkI := if Nat.blt ke n then
    DInterval.neg (DInterval.mulNat n (binomPmfBounds5To9DI (Nat.sub n 1) pre.plU pre.puU pre.plI pre.puI ke))
    else DInterval.zero
  set gpHi := (diAbs5To9 (DInterval.sub dBkI (DInterval.mul pdfI dxI))).hi
  have hgp_all : ∀ x ∈ Icc p_l p_u,
      let v_x := x * (1 - x)
      let z_x := ((min ke n : ℕ) : ℝ) + u_l - (n : ℝ) * x
      let x_arg := z_x / (Real.sqrt (n : ℝ) * Real.sqrt v_x)
      let dx := (-(n : ℝ) / Real.sqrt v_x + z_x * ((x - 1 / 2) / (v_x * Real.sqrt v_x))) /
        Real.sqrt (n : ℝ)
      |(if ke < n then -(n : ℝ) * signBinomWeight (n - 1) x ke else 0) -
        gaussianPDFReal 0 1 x_arg * dx| ≤ gpHi.toReal := by
    intro x hx
    dsimp only
    have hx_box : pBoxI.mem x := ⟨hpre.pl_m.1.trans hx.1, hx.2.trans hpre.pu_m.2⟩
    have hvx_m : pre.vI.mem (x * (1 - x)) := hpre.v_all x hx
    have hsqvx_m := DInterval.mem_sqrtChecked hsqVI_eq hvx_m
    have hsqnvx_m := DInterval.mem_mul hpre.sqn_m hsqvx_m
    have hv32_m := DInterval.mem_mul hvx_m hsqvx_m
    have hzx_m : zxI.mem (((min ke n : ℕ) : ℝ) + u_l - (n : ℝ) * x) :=
      DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat kEff) hul_m)
        (by simpa using DInterval.mem_mulNat n hx_box)
    have hxarg_m := mem_divIccPosDI hsqnVI_pg hzx_m hsqnvx_m
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    have hdpsi_m := mem_divIccPosDI hv32I_pg (DInterval.mem_sub hx_box hhalf) hv32_m
    have hneg_n_sqv : (DInterval.neg (DInterval.divPos (DInterval.ofNat n) sqVI)).mem
        (-(n : ℝ) / Real.sqrt (x * (1 - x))) := by
      simpa [neg_div] using DInterval.mem_neg (DInterval.mem_divPos hsqVI_pg (DInterval.mem_ofNat n) hsqvx_m)
    have hsqn_pg_full : pre.sqnI.posGuard = true := hsqn_pg
    have hdx_m := mem_divIccPosDI hsqn_pg_full
      (DInterval.mem_add hneg_n_sqv (DInterval.mem_mul hzx_m hdpsi_m)) hpre.sqn_m
    have hxa_abs := mem_diAbs5To9 hxarg_m
    have hpdf_m := mem_gaussPDFAbsFastDI htab
      (max_le (abs_nonneg _) hxa_abs.1) (hxa_abs.2.trans (le_max_right 0 _))
    have hdBk_m : dBkI.mem (if ke < n then -(n : ℝ) * signBinomWeight (n - 1) x ke else 0) := by
      by_cases hlt : ke < n
      · have hblt : Nat.blt ke n = true := Nat.blt_eq.mpr hlt
        simp only [dBkI, hlt, hblt, ↓reduceIte]
        have hke_le : ke ≤ n - 1 := by omega
        have hpmf := binomPmfBounds5To9DI_sound hnm1_pos hke_le
          hpre.pl_v hpre.pu_v hpre.pl0 hpre.pu1 hpre.pl_m hpre.pu_m hx
        simpa [neg_mul] using DInterval.mem_neg (DInterval.mem_mulNat n hpmf)
      · have hblt_f : Nat.blt ke n = false := by
          cases hb : Nat.blt ke n
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hlt
        simp only [dBkI, hlt, hblt_f, Bool.false_eq_true, ↓reduceIte]
        unfold DInterval.zero DInterval.mem; simp
    exact (mem_diAbs5To9 (DInterval.mem_sub hdBk_m (DInterval.mem_mul hpdf_m hdx_m))).2
  have hgp_nn : 0 ≤ gpHi.toReal := (abs_nonneg _).trans (hgp_all p hpre.hp)
  have hmvt := bernoulli_gaussian_mvt_s_affine_le hn_pos hpre.pl_pos hpu_lt1 hpre.hp
    hpre.v_lo_pos (fun x hx => (hpre.v_all x hx).1) hu hs0_nn hs1_nn
    phi0Hi5To9I_lo_ge hgp_nn hgp_all
  dsimp only at hmvt
  -- Rewrite `signScaleH P` as `√(p*(1-p) + (1-p)*s₀ + p*s₁)`:
  obtain ⟨_, _, hhw⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by dsimp [p]; linarith
  have hh_sqrt_eq : Real.sqrt (p * (1 - p) + (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
      p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)) = signScaleH P := by
    have hsq : p * (1 - p) + (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = (signScaleH P) ^ 2 := by
      rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance Mixture.signNoiseBudget; rw [hqc]; ring
    rw [hsq, Real.sqrt_sq (signScaleH_pos hP).le]
  rw [hh_sqrt_eq] at hmvt
  set c0Hi := SInt.add
    (SInt.sub (binomCdfHi5To9DI n pre.pmI kEff) (gaussCDFLoFastDI tTree node512 (divIccPosDI zmI (DInterval.mul pre.sqnI sqVm)).lo))
    (DInterval.mul (ptDI gpHi) pre.epI).hi
  set cs0Hi := (DInterval.mul pre.quI (ptDI sCoeffHi)).hi
  set cs1Hi := (DInterval.mul pre.puI (ptDI sCoeffHi)).hi
  have hc0_le :
      ((∑ j ∈ Finset.range (kEff + 1), signBinomWeight n p_m j) -
        gaussianCDF (z_m / (Real.sqrt (n : ℝ) * Real.sqrt v_m))) + gpHi.toReal * e_p ≤ c0Hi.toReal := by
    dsimp [c0Hi]; rw [SInt.toReal_add]
    have hm := (DInterval.mem_mul (ptDI_mem_self gpHi) hpre.ep_m).2
    dsimp only [e_p, p_u, p_l] at hm ⊢
    linarith [hgm_le, hm]
  have hlin_comb :
      c0Hi.toReal + cs0Hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        cs1Hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      ∑ v : Fin 4 × Fin 4, w v * (c0Hi.toReal + cs0Hi.toReal * vS0 v + cs1Hi.toReal * vS1 v) := by
    have hc_sum : c0Hi.toReal = ∑ v : Fin 4 × Fin 4, w v * c0Hi.toReal := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    conv_lhs => rw [hc_sum, hs0_eq, hs1_eq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  refine hmvt.trans ?_
  have hstep1 :
      ((∑ j ∈ Finset.range (min ke n + 1), signBinomWeight n p_m j) -
          gaussianCDF (z_m / (Real.sqrt (n : ℝ) * Real.sqrt v_m))) +
        gpHi.toReal * e_p +
        (1 - p_l) * s_coeff * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        p_u * s_coeff * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
      c0Hi.toReal + cs0Hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        cs1Hi.toReal * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
    have hk_eq : min ke n = kEff := rfl
    rw [hk_eq]
    exact add_le_add (add_le_add hc0_le (mul_le_mul_of_nonneg_right hcs0_le hs0_nn))
      (mul_le_mul_of_nonneg_right hcs1_le hs1_nn)
  refine hstep1.trans ?_
  rw [hlin_comb, ← h5]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
  rw [Grid16.get_map]
  simp only [SInt.toReal_add]
  have hm0 := (DInterval.mem_mul (ptDI_mem_self cs0Hi) (hv_mem v).2.2.1).2
  have hm1 := (DInterval.mem_mul (ptDI_mem_self cs1Hi) (hv_mem v).2.2.2.1).2
  linarith [hm0, hm1]

theorem evalBaseVec5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n ke baseCode : Nat} {a₀ a₁ u_l u : ℝ} {pre : CellCountPrecompDI} {ulI : DInterval} {bvec : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v ∧
      (pre.verts.get v).s0.mem (vS0 v) ∧ (pre.verts.get v).s1.mem (vS1 v) ∧
      (pre.verts.get v).m0.mem (vM0 v) ∧ (pre.verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hul_m : ulI.mem u_l) (hu : u_l ≤ u)
    (h : evalBaseVec5To9DI tTree node512 pre ke ulI baseCode = some bvec) :
    (∑ j ∈ Finset.range (ke + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((ke : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      ∑ v : Fin 4 × Fin 4, w v * (bvec.get v).toReal := by
  unfold evalBaseVec5To9DI at h
  by_cases hc0 : Nat.beq baseCode 0 = true
  · simp only [hc0, ↓reduceIte] at h
    exact evalBaseVecCode0DI_sound hP htab hpre hw_sum hul_m hu h
  · have hc0_f := Bool.eq_false_iff.mpr hc0
    simp only [hc0_f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hc1 : Nat.beq baseCode 1 = true
    · simp only [hc1, ↓reduceIte] at h
      exact evalBaseVecCode1DI_sound hP htab hpre hw_nn hw_sum hv_mem hs0_eq hs1_eq hul_m hu h
    · have hc1_f := Bool.eq_false_iff.mpr hc1
      simp [hc1_f] at h

/-! ## 3. Incoming Candidate Evaluator Soundness (`evalIncJVec5To9DI_sound`) -/

theorem evalIncJVec5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n ke j incCode : Nat} (hkj : ke < j)
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {ajHi : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (hvj_spec : ∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
      j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v))
    (hvjm_spec : ∀ {j : Nat} {vmI : DInterval}, listGetOpt pre.vjM j = some vmI →
      j ≤ n ∧ ∃ vm ≥ 0, vmI.mem vm)
    (hvjh_spec : ∀ {j : Nat} {vh : SInt}, listGetOpt pre.vjHi j = some vh →
      j ≤ n ∧ 0 ≤ vh.toReal ∧
      (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ vh.toReal)
    (hm3_spec : ∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
      j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v))
    (hmgf1_spec : ∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
      listGetOpt pre.mgf1Table idx = some (some (tU, byJ)) →
      listGetOpt byJ j = some (some facV) →
      tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal))
    (hmgf2_spec : ∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
      listGetOpt pre.mgf2Table idx = some (some (tU, byJ)) →
      listGetOpt byJ j = some (some facV) →
      tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal))
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalIncJVec5To9DI tTree node512 pre ke j uuI incCode = some ajHi) :
    (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (ke : ℝ))} ≤
      ∑ v : Fin 4 × Fin 4, w v * (ajHi.get v).toReal := by
  let μ := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  have hconst_sum : ∀ (c : SInt), (∑ v : Fin 4 × Fin 4, w v * ((Grid16.const c).get v).toReal) = c.toReal := by
    intro c; simp only [Grid16.get_const, ← Finset.sum_mul, hw_sum, one_mul]
  unfold evalIncJVec5To9DI at h
  by_cases hc0 : Nat.beq incCode 0 = true
  · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
    subst h; rw [hconst_sum]
    have hle1 : μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (ke : ℝ))} ≤ 1 :=
      measureReal_le_one
    exact hle1.trans (by simpa using (DInterval.mem_ofNat 1).2)
  · have hc0_f := Bool.eq_false_iff.mpr hc0
    simp only [hc0_f, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hd_g, h1⟩ := guard_cond_eq_some h; clear h
    obtain ⟨vjV, hvj_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
    simp only [Bool.and_eq_true] at hd_g
    rcases hd_g with ⟨hdj_pg, hdj2_pg⟩
    obtain ⟨hj_le, hvj_m⟩ := hvj_spec hvj_get
    set djI := DInterval.sub (DInterval.ofNat (Nat.sub j ke)) uuI
    set dj2I := DInterval.sq djI
    set d := ((j : ℝ) - (ke : ℝ)) - u_hi
    have hjk_cast : ((Nat.sub j ke : ℕ) : ℝ) = (j : ℝ) - (ke : ℝ) := by
      simpa using Nat.cast_sub hkj.le
    have hdj_m : djI.mem d := by
      dsimp [djI, d]
      rw [← hjk_cast]
      exact DInterval.mem_sub (DInterval.mem_ofNat (Nat.sub j ke)) huu_m
    have hdj2_m : dj2I.mem (d ^ 2) := DInterval.mem_sq hdj_m
    have hd_pos : 0 < d := ((DInterval.posGuard_iff djI).mp hdj_pg).trans_le hdj_m.1
    have hmono_ev :
        μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (ke : ℝ))} ≤
          μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} :=
      measureReal_mono fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; dsimp [d]; linarith
    refine hmono_ev.trans ?_
    set V_j := (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
      (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)
    have hV_nn : 0 ≤ V_j := by
      dsimp [V_j]
      have hs0 : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      have hs1 : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      positivity
    have hVj_comb : V_j = ∑ v : Fin 4 × Fin 4, w v * ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v) := by
      dsimp [V_j]; rw [hs0_eq, hs1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    -- Dispatch `incCode`:
    by_cases hc1 : Nat.beq incCode 1 = true
    · simp only [hc1, ↓reduceIte, Grid16.forceSInt_eq, Option.some.injEq] at h2
      have hcheb := prob_commonNoiseSum_le_chebyshev
        (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
        (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 hj_le hd_pos
      refine hcheb.trans ?_
      change V_j / d ^ 2 ≤ _
      rw [hVj_comb, Finset.sum_div, ← h2]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_div_assoc, Grid16.get_map]
      exact mul_le_mul_of_nonneg_left (DInterval.mem_divPos hdj2_pg (hvj_m v) hdj2_m).2 (hw_nn v)
    · have hc1_f := Bool.eq_false_iff.mpr hc1
      simp only [hc1_f, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hc2 : Nat.beq incCode 2 = true
      · simp only [hc2, ↓reduceIte] at h2
        obtain ⟨vh, hvh_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
        obtain ⟨hden_pg, h4⟩ := guard_cond_eq_some h3; clear h3
        simp only [forceHighSInt_eq, Option.some.injEq] at h4
        subst h4; rw [hconst_sum]
        obtain ⟨_, hvh_nn, hvh_ge⟩ := hvjh_spec hvh_get
        have hcant := prob_commonNoiseSum_le_cantelli
          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
          (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
          hj_le hvh_nn hvh_ge hd_pos
        exact hcant.trans (DInterval.mem_divPos hden_pg (ptDI_mem_self vh)
          (DInterval.mem_add (ptDI_mem_self vh) hdj2_m)).2
      · have hc2_f := Bool.eq_false_iff.mpr hc2
        simp only [hc2_f, Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hc3 : Nat.beq incCode 3 = true
        · simp only [hc3, ↓reduceIte] at h2
          obtain ⟨vmI, hvm_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
          obtain ⟨hden_g, h4⟩ := guard_cond_eq_some h3; clear h3
          simp only [Grid16.forceSInt_eq, Option.some.injEq] at h4
          simp only [Bool.and_eq_true] at hden_g
          rcases hden_g with ⟨hden_pg, hden2_pg⟩
          obtain ⟨_, vm, hvm_nn, hvm_m⟩ := hvjm_spec hvm_get
          have hcant := prob_commonNoiseSum_le_cantelli
            (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
            (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
            (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
            hj_le hV_nn le_rfl hd_pos
          have htan := cantelli_le_tangent hV_nn hvm_nn hd_pos
          set c0_r := vm / (vm + d ^ 2)
          set c1_r := d ^ 2 / (vm + d ^ 2) ^ 2
          have hc0_m := DInterval.mem_divPos hden_pg hvm_m (DInterval.mem_add hvm_m hdj2_m)
          have hc1_m := DInterval.mem_divPos hden2_pg hdj2_m (DInterval.mem_sq (DInterval.mem_add hvm_m hdj2_m))
          have haff_comb : c0_r + c1_r * (V_j - vm) =
              ∑ v : Fin 4 × Fin 4, w v * (c0_r + c1_r * (((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v) - vm)) := by
            have hc_sum : (c0_r - c1_r * vm) = ∑ v : Fin 4 × Fin 4, w v * (c0_r - c1_r * vm) := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
            rw [show c0_r + c1_r * (V_j - vm) = (c0_r - c1_r * vm) + c1_r * V_j by ring,
              hc_sum, hVj_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          refine (hcant.trans htan).trans ?_
          change c0_r + c1_r * (V_j - vm) ≤ _
          rw [haff_comb, ← h4]
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
          rw [Grid16.get_map]
          exact (DInterval.mem_add hc0_m (DInterval.mem_mul hc1_m (DInterval.mem_sub (hvj_m v) hvm_m))).2
        · have hc3_f := Bool.eq_false_iff.mpr hc3
          simp only [hc3_f, Bool.false_eq_true, ↓reduceIte] at h2
          by_cases hc46 : (Nat.ble 4 incCode && Nat.ble incCode 6) = true
          · simp only [hc46, ↓reduceIte] at h2
            obtain ⟨rmU, hrm_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
            obtain ⟨vmI, hvm_get, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
            obtain ⟨m3J, hm3_get, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
            obtain ⟨_, h6⟩ := guard_cond_eq_some h5; clear h5
            obtain ⟨⟨bI, c2I, c0I⟩, hqc_eq, h7⟩ := Option.bind_eq_some_iff.mp h6; clear h6
            simp only [Grid16.forceSInt_eq, Option.some.injEq] at h7
            rw [hpre.hn_eq] at hqc_eq
            obtain ⟨_, hm3_m⟩ := hm3_spec hm3_get
            obtain ⟨O₀, _, _, ho0_hi, hout0⟩ := hpre.o0_bounds
            obtain ⟨O₁, hO₁_nn, _, _, hout1⟩ := hpre.o1_bounds
            have ho0u_nn : 0 ≤ pre.o0uHi.toReal := (by assumption : 0 ≤ O₀).trans ho0_hi
            set r_pt := (DInterval.neg (DInterval.mul (DInterval.divPos vmI djI) (DInterval.ofURat rmU))).lo.toReal
            set R_j := (n - j : ℕ) * pre.o0uHi.toReal + (j : ℝ) * pre.a1MaxPt.lo.toReal
            have hrYj_ge : R_j ≤ (DInterval.add
                (DInterval.mulNat (Nat.sub n j) (ptDI pre.o0uHi))
                (DInterval.mulNat j pre.a1MaxPt)).hi.toReal :=
              (DInterval.mem_add
                (DInterval.mem_mulNat (Nat.sub n j) (ptDI_mem_self pre.o0uHi))
                (DInterval.mem_mulNat j hpre.a1Max_m)).2
            set R_pt := (DInterval.add
              (DInterval.mulNat (Nat.sub n j) (ptDI pre.o0uHi))
              (DInterval.mulNat j pre.a1MaxPt)).hi.toReal
            -- Apply `prob_commonNoiseSum_le_quasiconcave_cubic` with outward caps `(O₀_cap, a₁_cap)` giving `R_pt`?
            -- Even simpler: `-O₀_cap ≤ U₀` and `-a₁_cap ≤ U₁` for ANY larger caps, OR pick `O₀_cap, a₁_cap`?
            -- Wait: since `j > ke ≥ 0`, `1 ≤ j`! So choose `O₀' := pre.o0uHi.toReal` and
            -- `a₁' := (R_pt - (n - j) * pre.o0uHi.toReal) / j ≥ pre.a1MaxPt.lo.toReal ≥ a₁ ≥ 0`!
            have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkj)
            set a1_eff := (R_pt - (n - j : ℕ) * pre.o0uHi.toReal) / (j : ℝ)
            have ha1_eff_ge : pre.a1MaxPt.lo.toReal ≤ a1_eff := by
              dsimp [a1_eff]; rw [le_div_iff₀ hj_pos]; dsimp [R_j] at hrYj_ge; linarith
            have ha1_eff_nn : 0 ≤ a1_eff := hpre.a1Max_nn.trans ha1_eff_ge
            have hRj_eq : (n - j : ℕ) * pre.o0uHi.toReal + (j : ℝ) * a1_eff = R_pt := by
              dsimp [a1_eff]; field_simp [hj_pos.ne']; ring
            obtain ⟨hrd_lt, hdR_lt, hb_m, hc2_m, hc0_m⟩ :=
              quasiconcaveCubicCoeffs5To9DI_sound hqc_eq
                (ptDI_mem_self _) hdj_m (ptDI_mem_self _)
            have hdR_eff : d < (n - j : ℕ) * pre.o0uHi.toReal + (j : ℝ) * a1_eff := by
              rwa [hRj_eq]
            have hprob := prob_commonNoiseSum_le_quasiconcave_cubic
              (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
              (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
              ho0u_nn hpre.a0_nn ha1_eff_nn hO₁_nn
              ((hout0.mono fun u hu => by linarith [ho0_hi]).and hpre.b0)
              ((hpre.b1.mono fun u hu => by linarith [hpre.a1_in.2, ha1_eff_ge]).and hout1)
              hj_le hrd_lt hdR_eff
            dsimp only at hprob
            rw [hRj_eq] at hprob
            set inv_d := 1 / (d - r_pt) ^ 2
            set inv_R := 1 / (R_pt - r_pt) ^ 2
            set B_qc := (inv_d - inv_R) / (R_pt - d)
            set A_qc := inv_d + B_qc * d
            have hM3_comb : (n - j : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
                (j : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) =
                ∑ v : Fin 4 × Fin 4, w v * ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v) := by
              rw [hm0_eq, hm1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
            have htot_comb :
                B_qc * ((n - j : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
                  (j : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
                (A_qc + 2 * B_qc * r_pt) * V_j + A_qc * r_pt ^ 2 =
                ∑ v : Fin 4 × Fin 4, w v *
                  (B_qc * ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v) +
                    (A_qc + 2 * B_qc * r_pt) * ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v) +
                    A_qc * r_pt ^ 2) := by
              have hc_sum : A_qc * r_pt ^ 2 = ∑ v : Fin 4 × Fin 4, w v * (A_qc * r_pt ^ 2) := by
                rw [← Finset.sum_mul, hw_sum, one_mul]
              conv_lhs => rw [hM3_comb, hVj_comb, hc_sum]
              rw [Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
            refine hprob.trans ?_
            change B_qc * _ + (A_qc + 2 * B_qc * r_pt) * V_j + A_qc * r_pt ^ 2 ≤ _
            rw [htot_comb, ← h7]
            refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
            rw [Grid16.get_zipWith]
            exact (DInterval.mem_add
              (DInterval.mem_add (DInterval.mem_mul hb_m (hm3_m v)) (DInterval.mem_mul hc2_m (hvj_m v)))
              hc0_m).2
          · have hc46_f := Bool.eq_false_iff.mpr hc46
            simp only [hc46_f, Bool.false_eq_true, ↓reduceIte] at h2
            by_cases hc711 : (Nat.ble 7 incCode && Nat.ble incCode 11) = true
            · simp only [hc711, ↓reduceIte] at h2
              obtain ⟨entryOpt, hg1_opt, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
              obtain ⟨⟨tU, byJ⟩, rfl, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
              obtain ⟨facOpt, hg2_opt, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
              obtain ⟨facV, rfl, h6⟩ := Option.bind_eq_some_iff.mp h5; clear h5
              simp only [Grid16.forceSInt_eq, Option.some.injEq] at h6
              obtain ⟨ht_v, _, hmgf⟩ := hmgf1_spec hg1_opt hg2_opt
              have htd_m := DInterval.mem_mul (DInterval.mem_ofURat ht_v) hdj_m
              have htd_nn : 0 ≤ tU.toReal * d := mul_nonneg tU.toReal_nonneg hd_pos.le
              have hexp_le : Real.exp (-tU.toReal * d) ≤
                  (expNegHiFastDI tTree node512 (DInterval.mul (DInterval.ofURat tU) djI).lo).toReal := by
                rw [show -tU.toReal * d = -(tU.toReal * d) by ring]
                exact expNegHiFastDI_sound htab (max_le htd_nn htd_m.1)
              have hsum_nn : 0 ≤ ∑ v, w v * (facV.get v).toReal :=
                (Real.exp_pos (-tU.toReal * d)).le |> fun _ => by
                  by_contra hlt
                  have : Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal) < 0 :=
                    mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_not_ge hlt)
                  linarith [measureReal_nonneg.trans (hmgf d)]
              refine (hmgf d).trans ?_
              refine (mul_le_mul_of_nonneg_right hexp_le hsum_nn).trans ?_
              rw [Finset.mul_sum, ← h6]
              refine Finset.sum_le_sum fun v _ => ?_
              rw [Grid16.get_map, ← mul_assoc, mul_comm _ (w v), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (DInterval.mem_mul (ptDI_mem_self _) (ptDI_mem_self _)).2 (hw_nn v)
            · have hc711_f := Bool.eq_false_iff.mpr hc711
              simp only [hc711_f, Bool.false_eq_true, ↓reduceIte] at h2
              by_cases hc1214 : (Nat.ble 12 incCode && Nat.ble incCode 14) = true
              · simp only [hc1214, ↓reduceIte] at h2
                obtain ⟨entryOpt, hg1_opt, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
                obtain ⟨⟨tU, byJ⟩, rfl, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
                obtain ⟨facOpt, hg2_opt, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
                obtain ⟨facV, rfl, h6⟩ := Option.bind_eq_some_iff.mp h5; clear h5
                simp only [Grid16.forceSInt_eq, Option.some.injEq] at h6
                obtain ⟨ht_v, _, hmgf⟩ := hmgf2_spec hg1_opt hg2_opt
                have htd_m := DInterval.mem_mul (DInterval.mem_ofURat ht_v) hdj_m
                have htd_nn : 0 ≤ tU.toReal * d := mul_nonneg tU.toReal_nonneg hd_pos.le
                have hexp_le : Real.exp (-tU.toReal * d) ≤
                    (expNegHiFastDI tTree node512 (DInterval.mul (DInterval.ofURat tU) djI).lo).toReal := by
                  rw [show -tU.toReal * d = -(tU.toReal * d) by ring]
                  exact expNegHiFastDI_sound htab (max_le htd_nn htd_m.1)
                have hsum_nn : 0 ≤ ∑ v, w v * (facV.get v).toReal := by
                  by_contra hlt
                  have : Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal) < 0 :=
                    mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_not_ge hlt)
                  linarith [measureReal_nonneg.trans (hmgf d)]
                refine (hmgf d).trans ?_
                refine (mul_le_mul_of_nonneg_right hexp_le hsum_nn).trans ?_
                rw [Finset.mul_sum, ← h6]
                refine Finset.sum_le_sum fun v _ => ?_
                rw [Grid16.get_map, ← mul_assoc, mul_comm _ (w v), mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (DInterval.mem_mul (ptDI_mem_self _) (ptDI_mem_self _)).2 (hw_nn v)
              · have hc1214_f := Bool.eq_false_iff.mpr hc1214
                simp [hc1214_f] at h2

/-! ## 4. Outgoing Candidate Evaluator Soundness (`evalOutVecLo5To9DI_sound`) -/

private theorem evalOutVec1To6DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n ke outCode : Nat} (_hout_hi : outCode ≤ 6)
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {lkLo : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (hvj_spec : ∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
      j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v))
    (hvjm_spec : ∀ {j : Nat} {vmI : DInterval}, listGetOpt pre.vjM j = some vmI →
      j ≤ n ∧ ∃ vm ≥ 0, vmI.mem vm)
    (hvjh_spec : ∀ {j : Nat} {vh : SInt}, listGetOpt pre.vjHi j = some vh →
      j ≤ n ∧ 0 ≤ vh.toReal ∧
      (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ vh.toReal)
    (hm3_spec : ∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
      j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v))
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalOutVec1To6DI pre ke uuI outCode = some lkLo) :
    (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)} := by
  let μ := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω => commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) ke
  have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hconst_sum : ∀ (c : SInt), (∑ v : Fin 4 × Fin 4, w v * ((Grid16.const c).get v).toReal) = c.toReal := by
    intro c; simp only [Grid16.get_const, ← Finset.sum_mul, hw_sum, one_mul]
  unfold evalOutVec1To6DI at h
  obtain ⟨hdk_g, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨vkV, hvk_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  simp only [Bool.and_eq_true] at hdk_g
  rcases hdk_g with ⟨hdk_pg, hdk2_pg⟩
  obtain ⟨hke_le, hvk_m⟩ := hvj_spec hvk_get
  set dkI := DInterval.neg uuI
  set dk2I := DInterval.sq dkI
  set d := -u_hi
  have hdk_m : dkI.mem d := DInterval.mem_neg huu_m
  have hdk2_m : dk2I.mem (d ^ 2) := DInterval.mem_sq hdk_m
  have hd_pos : 0 < d := ((DInterval.posGuard_iff dkI).mp hdk_pg).trans_le hdk_m.1
  set V_k := (n - ke : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
    (ke : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)
  have hVk_nn : 0 ≤ V_k := by
    dsimp [V_k]
    have hs0 : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hs1 : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    positivity
  have hVk_comb : V_k = ∑ v : Fin 4 × Fin 4, w v * ((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) := by
    dsimp [V_k]; rw [hs0_eq, hs1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hneg_d : -d = u_hi := neg_neg u_hi
  by_cases hc1 : Nat.beq outCode 1 = true
  · simp only [hc1, ↓reduceIte, Grid16.forceSInt_eq, Option.some.injEq] at h2
    have hcheb := prob_commonNoiseSum_le_chebyshev
      (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
      (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
      (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 hke_le hd_pos
    dsimp only at hcheb
    rw [hneg_d] at hcheb
    have hcomp := prob_gt_ge_one_sub_of_le_neg hWm hu hcheb
    refine le_trans ?_ hcomp
    have hcomb : 1 - V_k / d ^ 2 = ∑ v : Fin 4 × Fin 4, w v * (1 - ((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) / d ^ 2) := by
      have h1_sum : (1 : ℝ) = ∑ v : Fin 4 × Fin 4, w v * 1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [h1_sum, hVk_comb]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    change _ ≤ 1 - V_k / d ^ 2
    rw [hcomb, ← h2]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    rw [Grid16.get_map]
    exact (DInterval.mem_sub h1_m (DInterval.mem_divPos hdk2_pg (hvk_m v) hdk2_m)).1
  · have hc1_f := Bool.eq_false_iff.mpr hc1
    simp only [hc1_f, Bool.false_eq_true, ↓reduceIte] at h2
    by_cases hc2 : Nat.beq outCode 2 = true
    · simp only [hc2, ↓reduceIte] at h2
      obtain ⟨vmI, hvm_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
      obtain ⟨hden_g, h4⟩ := guard_cond_eq_some h3; clear h3
      simp only [Grid16.forceSInt_eq, Option.some.injEq] at h4
      simp only [Bool.and_eq_true] at hden_g
      rcases hden_g with ⟨hden_pg, hden2_pg⟩
      obtain ⟨_, vm, hvm_nn, hvm_m⟩ := hvjm_spec hvm_get
      have hcant := prob_commonNoiseSum_le_cantelli
        (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
        (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
        hke_le hVk_nn le_rfl hd_pos
      have htan := cantelli_le_tangent hVk_nn hvm_nn hd_pos
      have hct := hcant.trans htan
      rw [hneg_d] at hct
      have hcomp := prob_gt_ge_one_sub_of_le_neg hWm hu hct
      refine le_trans ?_ hcomp
      set c0_r := vm / (vm + d ^ 2)
      set c1_r := d ^ 2 / (vm + d ^ 2) ^ 2
      have hc0_m := DInterval.mem_divPos hden_pg hvm_m (DInterval.mem_add hvm_m hdk2_m)
      have hc1_m := DInterval.mem_divPos hden2_pg hdk2_m (DInterval.mem_sq (DInterval.mem_add hvm_m hdk2_m))
      have hcomb : 1 - (c0_r + c1_r * (V_k - vm)) =
          ∑ v : Fin 4 × Fin 4, w v * (1 - (c0_r + c1_r * (((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) - vm))) := by
        have hc_sum : (1 - c0_r + c1_r * vm) = ∑ v : Fin 4 × Fin 4, w v * (1 - c0_r + c1_r * vm) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        rw [show 1 - (c0_r + c1_r * (V_k - vm)) = (1 - c0_r + c1_r * vm) - c1_r * V_k by ring,
          hc_sum, hVk_comb, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      change _ ≤ 1 - (c0_r + c1_r * (V_k - vm))
      rw [hcomb, ← h4]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
      rw [Grid16.get_map]
      exact (DInterval.mem_sub h1_m
        (DInterval.mem_add hc0_m (DInterval.mem_mul hc1_m (DInterval.mem_sub (hvk_m v) hvm_m)))).1
    · have hc2_f := Bool.eq_false_iff.mpr hc2
      simp only [hc2_f, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hc3 : Nat.beq outCode 3 = true
      · simp only [hc3, ↓reduceIte] at h2
        obtain ⟨vh, hvh_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
        obtain ⟨hden_pg, h4⟩ := guard_cond_eq_some h3; clear h3
        simp only [forceHighSInt_eq, Option.some.injEq] at h4
        subst h4; rw [hconst_sum]
        obtain ⟨_, hvh_nn, hvh_ge⟩ := hvjh_spec hvh_get
        have hcant := prob_commonNoiseSum_le_cantelli
          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
          (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
          hke_le hvh_nn hvh_ge hd_pos
        dsimp only at hcant
        rw [hneg_d] at hcant
        have hcomp := prob_gt_ge_one_sub_of_le_neg hWm hu hcant
        exact (DInterval.mem_sub h1_m
          (DInterval.mem_divPos hden_pg (ptDI_mem_self vh) (DInterval.mem_add (ptDI_mem_self vh) hdk2_m))).1.trans hcomp
      · have hc3_f := Bool.eq_false_iff.mpr hc3
        simp only [hc3_f, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨rmU, hrm_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
        obtain ⟨vmI, _, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
        obtain ⟨m3K, hm3_get, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
        obtain ⟨_, h6⟩ := guard_cond_eq_some h5; clear h5
        obtain ⟨⟨bI, c2I, c0I⟩, hqc_eq, h7⟩ := Option.bind_eq_some_iff.mp h6; clear h6
        simp only [Grid16.forceSInt_eq, Option.some.injEq] at h7
        rw [hpre.hn_eq] at hqc_eq
        obtain ⟨_, hm3_m⟩ := hm3_spec hm3_get
        obtain ⟨O₀, hO₀_nn, _, ho0_hi, hout0⟩ := hpre.o0_bounds
        obtain ⟨O₁, hO₁_nn, _, _, hout1⟩ := hpre.o1_bounds
        have ho0u_nn : 0 ≤ pre.o0uHi.toReal := hO₀_nn.trans ho0_hi
        set r_pt := (DInterval.neg (DInterval.mul (DInterval.divPos vmI dkI) (DInterval.ofURat rmU))).lo.toReal
        set R_pt := (DInterval.add
          (DInterval.mulNat (Nat.sub n ke) (ptDI pre.o0uHi))
          (DInterval.mulNat ke pre.a1MaxPt)).hi.toReal
        have hrYk_ge : (n - ke : ℕ) * pre.o0uHi.toReal + (ke : ℝ) * pre.a1MaxPt.lo.toReal ≤ R_pt :=
          (DInterval.mem_add
            (DInterval.mem_mulNat (Nat.sub n ke) (ptDI_mem_self pre.o0uHi))
            (DInterval.mem_mulNat ke hpre.a1Max_m)).2
        obtain ⟨hrd_lt, hdR_lt, hb_m, hc2_m, hc0_m⟩ :=
          quasiconcaveCubicCoeffs5To9DI_sound hqc_eq (ptDI_mem_self _) hdk_m (ptDI_mem_self _)
        -- Construct `(O₀_eff, a₁_eff)` ≥ `(pre.o0uHi, pre.a1MaxPt.lo)` with `(n - ke) * O₀_eff + ke * a₁_eff = R_pt`
        -- (since `n ≥ 5`, either `ke > 0` or `n - ke > 0`!):
        have hex_caps : ∃ O₀_eff a₁_eff : ℝ,
            pre.o0uHi.toReal ≤ O₀_eff ∧ pre.a1MaxPt.lo.toReal ≤ a₁_eff ∧
            (n - ke : ℕ) * O₀_eff + (ke : ℝ) * a₁_eff = R_pt := by
          rcases Nat.eq_zero_or_pos ke with rfl | hke_pos
          · have hn_pos_r : (0 : ℝ) < (n : ℝ) := by have := hpre.hn5; exact_mod_cast (show 0 < n by omega)
            refine ⟨R_pt / (n : ℝ), pre.a1MaxPt.lo.toReal, ?_, le_rfl, ?_⟩
            · rw [le_div_iff₀ hn_pos_r]
              simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hrYk_ge
              linarith
            · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
              exact mul_div_cancel₀ R_pt hn_pos_r.ne'
          · have hke_pos_r : (0 : ℝ) < (ke : ℝ) := Nat.cast_pos.mpr hke_pos
            refine ⟨pre.o0uHi.toReal, (R_pt - (n - ke : ℕ) * pre.o0uHi.toReal) / (ke : ℝ), le_rfl, ?_, ?_⟩
            · rw [le_div_iff₀ hke_pos_r]; linarith
            · field_simp [hke_pos_r.ne']; ring
        obtain ⟨O₀_eff, a₁_eff, ho0_eff_ge, ha1_eff_ge, hRk_eq⟩ := hex_caps
        have hdR_eff : d < (n - ke : ℕ) * O₀_eff + (ke : ℝ) * a₁_eff := by rwa [hRk_eq]
        have hprob := prob_commonNoiseSum_le_quasiconcave_cubic
          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
          (ho0u_nn.trans ho0_eff_ge) hpre.a0_nn (hpre.a1Max_nn.trans ha1_eff_ge) hO₁_nn
          ((hout0.mono fun u hu => by linarith [ho0_hi, ho0_eff_ge]).and hpre.b0)
          ((hpre.b1.mono fun u hu => by linarith [hpre.a1_in.2, ha1_eff_ge]).and hout1)
          hke_le hrd_lt hdR_eff
        dsimp only at hprob
        rw [hRk_eq] at hprob
        set inv_d := 1 / (d - r_pt) ^ 2
        set inv_R := 1 / (R_pt - r_pt) ^ 2
        set B_qc := (inv_d - inv_R) / (R_pt - d)
        set A_qc := inv_d + B_qc * d
        change μ.real {ω | commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          B_qc * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
            (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
            (A_qc + 2 * B_qc * r_pt) * V_k + A_qc * r_pt ^ 2 at hprob
        rw [hneg_d] at hprob
        have hcomp := prob_gt_ge_one_sub_of_le_neg hWm hu hprob
        refine le_trans ?_ hcomp
        have hM3_comb : (n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
            (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) =
            ∑ v : Fin 4 × Fin 4, w v * ((n - ke : ℕ) * vM0 v + (ke : ℝ) * vM1 v) := by
          rw [hm0_eq, hm1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        have htot_comb :
            1 - (B_qc * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
              (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
              (A_qc + 2 * B_qc * r_pt) * V_k + A_qc * r_pt ^ 2) =
            ∑ v : Fin 4 × Fin 4, w v *
              (1 - (B_qc * ((n - ke : ℕ) * vM0 v + (ke : ℝ) * vM1 v) +
                (A_qc + 2 * B_qc * r_pt) * ((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) +
                A_qc * r_pt ^ 2)) := by
          have hc_sum : (1 - A_qc * r_pt ^ 2) = ∑ v : Fin 4 × Fin 4, w v * (1 - A_qc * r_pt ^ 2) := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          rw [show 1 - (B_qc * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
              (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
              (A_qc + 2 * B_qc * r_pt) * V_k + A_qc * r_pt ^ 2) =
            (1 - A_qc * r_pt ^ 2) - B_qc * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
              (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) -
              (A_qc + 2 * B_qc * r_pt) * V_k by ring]
          conv_lhs => rw [hc_sum, hM3_comb, hVk_comb]
          rw [Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [htot_comb, ← h7]
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
        rw [Grid16.get_zipWith]
        exact (DInterval.mem_sub h1_m
          (DInterval.mem_add
            (DInterval.mem_add (DInterval.mem_mul hb_m (hm3_m v)) (DInterval.mem_mul hc2_m (hvk_m v)))
            hc0_m)).1

private theorem evalOutVec7To10DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n ke outCode : Nat} (hke_le : ke ≤ n)
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {lkLo : Grid16 SInt}
    {w : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalOutVec7To10DI pre ke uuI outCode = some lkLo) :
    (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)} := by
  unfold evalOutVec7To10DI at h
  rw [hpre.hn_eq] at h
  obtain ⟨hg_ke, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨bwU, hbw_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨rwLo, hrw_opt, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  obtain ⟨hden_g, h4⟩ := guard_cond_eq_some h3; clear h3
  simp only [forceHighSInt_eq, Option.some.injEq] at h4
  subst h4
  simp only [Grid16.get_const, ← Finset.sum_mul, hw_sum, one_mul]
  simp only [Bool.and_eq_true] at hg_ke hden_g
  rcases hg_ke with ⟨hke1_b, _⟩
  rcases hden_g with ⟨hden1_pg, hden2_pg⟩
  have hke1 : 1 ≤ ke := Nat.le_of_ble_eq_true hke1_b
  obtain ⟨hbw_v, hbw_pos⟩ := out1OfKBws5To9_spec (listGetOpt_mem hbw_get)
  set B := bwU.toReal
  set bwI := DInterval.ofURat bwU
  have hbw_m : bwI.mem B := DInterval.mem_ofURat hbw_v
  set bReqI := DInterval.add (DInterval.add uuI bwI) (DInterval.mulNat (Nat.sub ke 1) pre.a1MaxPt)
  set b_true := u + B + ((ke : ℝ) - 1) * a₁
  have hke_sub_cast : ((Nat.sub ke 1 : ℕ) : ℝ) = (ke : ℝ) - 1 := by simpa using Nat.cast_sub hke1
  have hbReq_m : bReqI.mem (u_hi + B + ((ke : ℝ) - 1) * pre.a1MaxPt.lo.toReal) := by
    dsimp [bReqI]
    rw [← hke_sub_cast]
    exact DInterval.mem_add (DInterval.mem_add huu_m hbw_m)
      (DInterval.mem_mulNat (Nat.sub ke 1) hpre.a1Max_m)
  have hb_le_hi : b_true ≤ bReqI.hi.toReal := by
    have hk1_nn : 0 ≤ (ke : ℝ) - 1 := by rw [← hke_sub_cast]; positivity
    have hmul_le : ((ke : ℝ) - 1) * a₁ ≤ ((ke : ℝ) - 1) * pre.a1MaxPt.lo.toReal :=
      mul_le_mul_of_nonneg_left hpre.a1_in.2 hk1_nn
    linarith [hbReq_m.2]
  obtain ⟨O₁, hO₁_nn, ho1_lo, ho1_hi, hout1⟩ := hpre.o1_bounds
  obtain ⟨s0l, s0u, hs0l0, _, hs0u_m, hs₀⟩ := hpre.s0_in
  obtain ⟨s1l, s1u, _, hs1l_m, _, hs₁⟩ := hpre.s1_in
  have hs0u_nn : 0 ≤ s0u := hs0l0.trans (hs₀.1.trans hs₀.2)
  have h1_lo : (DInterval.ofNat 1).lo.toReal = 1 := by
    unfold DInterval.ofNat; rw [sint_false_toReal]; unfold prawitzGridScale; norm_num
  have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hsingle := single_copy_prob_gt_ge (μ := Mixture.positiveSignNoise P) measurable_id
    (Mixture.signNoises_centered hP).2 hpre.a1_nn hO₁_nn (hpre.b1.and hout1)
  have hrw_spec : 0 ≤ rwLo.toReal ∧ rwLo.toReal ≤ 1 ∧
      rwLo.toReal ≤ (Mixture.positiveSignNoise P).real {x | b_true < x} := by
    by_cases hc_triv : SInt.blt bReqI.hi (DInterval.neg pre.a1MaxPt).lo = true
    · simp only [hc_triv, ↓reduceIte, Option.some.injEq] at hrw_opt
      subst hrw_opt
      rw [h1_lo]
      have hneg_m := (DInterval.mem_neg hpre.a1Max_m).1
      have hlt_a1 : b_true < -a₁ := by
        linarith [(SInt.blt_iff _ _).mp hc_triv, hneg_m, hpre.a1_in.2, hb_le_hi]
      exact ⟨by norm_num, le_rfl, (hsingle.1 hlt_a1).symm.le⟩
    · have hc_triv_f := Bool.eq_false_iff.mpr hc_triv
      simp only [hc_triv_f, Bool.false_eq_true, ↓reduceIte] at hrw_opt
      by_cases hc_o1 : SInt.blt bReqI.hi pre.o1lLo = true
      · simp only [hc_o1, ↓reduceIte] at hrw_opt
        set bwHi := bReqI.hi
        set a1BwHi := mulNonnegIccHiDI pre.a1MinI.lo pre.a1MaxPt.hi bwHi
        set numLo := SInt.sub pre.s1lI.lo a1BwHi
        set denI := DInterval.mul (DInterval.add (ptDI pre.o1uHi) pre.a1MaxPt)
          (DInterval.sub (ptDI pre.o1uHi) (ptDI bwHi))
        by_cases hc_nd : (SInt.blt SInt.zero numLo && denI.posGuard) = true
        · simp only [hc_nd, ↓reduceIte, Option.some.injEq] at hrw_opt
          subst hrw_opt
          simp only [Bool.and_eq_true] at hc_nd
          rcases hc_nd with ⟨hnum_pos_b, hden_pg⟩
          have hnum_pos : 0 < numLo.toReal := by
            have := (SInt.blt_iff _ _).mp hnum_pos_b; rwa [SInt.toReal_zero] at this
          have hdiv_nn : 0 ≤ (DInterval.divPos (ptDI numLo) denI).lo.toReal :=
            divPos_lo_nonneg_of_nonneg (sint_neg_false_of_pos hnum_pos) (sint_neg_false_of_pos hnum_pos)
          rw [SInt.toReal_min, h1_lo]
          refine ⟨le_min (by norm_num) hdiv_nn, min_le_left _ _, ?_⟩
          have hmono_b : (Mixture.positiveSignNoise P).real {x | bwHi.toReal < x} ≤
              (Mixture.positiveSignNoise P).real {x | b_true < x} :=
            measureReal_mono fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith
          rcases lt_or_ge bwHi.toReal (-a₁) with hbw_lt | hbw_ge
          · exact (min_le_left _ _).trans ((hsingle.1 hbw_lt).symm.le.trans hmono_b)
          · refine (min_le_right _ _).trans (le_trans ?_ hmono_b)
            have hbw_o1 : bwHi.toReal < O₁ := ((SInt.blt_iff _ _).mp hc_o1).trans_le ho1_lo
            have hrev := (le_max_right _ _).trans (hsingle.2 hbw_ge hbw_o1)
            refine le_trans ?_ hrev
            have ha1_mul_hi : a₁ * bwHi.toReal ≤ a1BwHi.toReal :=
              le_mulNonnegIccHiDI hpre.a1_nn ⟨hpre.a1_in.1, hpre.a1_in.2.trans hpre.a1Max_m.2⟩ le_rfl
            have hnum_le : numLo.toReal ≤ (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) - a₁ * bwHi.toReal := by
              dsimp [numLo]; rw [SInt.toReal_sub]
              linarith [hs1l_m.1, hs₁.1, ha1_mul_hi]
            have hOa_pos : 0 < O₁ + a₁ := by linarith
            have hOb_pos : 0 < O₁ - bwHi.toReal := by linarith
            have hden_real_pos : 0 < (O₁ + a₁) * (O₁ - bwHi.toReal) := mul_pos hOa_pos hOb_pos
            have hden_le : (O₁ + a₁) * (O₁ - bwHi.toReal) ≤
                (pre.o1uHi.toReal + pre.a1MaxPt.lo.toReal) * (pre.o1uHi.toReal - bwHi.toReal) :=
              mul_le_mul (by linarith [ho1_hi, hpre.a1_in.2]) (by linarith [ho1_hi])
                hOb_pos.le (by linarith [ho1_hi, hpre.a1_in.2, hOa_pos])
            have hden_m : denI.mem
                ((pre.o1uHi.toReal + pre.a1MaxPt.lo.toReal) * (pre.o1uHi.toReal - bwHi.toReal)) :=
              DInterval.mem_mul (DInterval.mem_add (ptDI_mem_self pre.o1uHi) hpre.a1Max_m)
                (DInterval.mem_sub (ptDI_mem_self pre.o1uHi) (ptDI_mem_self bwHi))
            have hdiv_m := (DInterval.mem_divPos hden_pg (ptDI_mem_self numLo) hden_m).1
            have hq1 : numLo.toReal /
                ((pre.o1uHi.toReal + pre.a1MaxPt.lo.toReal) * (pre.o1uHi.toReal - bwHi.toReal)) ≤
                numLo.toReal / ((O₁ + a₁) * (O₁ - bwHi.toReal)) :=
              div_le_div_of_nonneg_left hnum_pos.le hden_real_pos hden_le
            have hq2 : numLo.toReal / ((O₁ + a₁) * (O₁ - bwHi.toReal)) ≤
                ((∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) - a₁ * bwHi.toReal) /
                  ((O₁ + a₁) * (O₁ - bwHi.toReal)) :=
              div_le_div_of_nonneg_right hnum_le hden_real_pos.le
            exact hdiv_m.trans (hq1.trans hq2)
        · have hc_nd_f := Bool.eq_false_iff.mpr hc_nd
          simp [hc_nd_f] at hrw_opt
      · have hc_o1_f := Bool.eq_false_iff.mpr hc_o1
        simp [hc_o1_f] at hrw_opt
  -- Assemble `facLo * pu0Lo ≤ (1 - (1 - r)^ke) * pu₀ ≤ P(W_ke > u)`:
  have hsev := prob_commonNoiseSum_gt_ge_single_event
    (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
    (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_centered hP).1
    hpre.a0Max_nn hpre.a1_nn hs0u_nn hs₀.2
    (hpre.b0.mono fun x hx => hx.trans hpre.a0_in.2) hpre.b1
    hrw_spec.1 hrw_spec.2.1 hke_le hbw_pos hrw_spec.2.2
  dsimp only at hsev
  set pu₀ := max (B ^ 2 / ((n - ke : ℕ) * s0u + B ^ 2))
    (B / (B + (n - ke : ℕ) * pre.a0MaxPt.lo.toReal))
  set bw2 := DInterval.sq bwI
  set den1 := DInterval.add (DInterval.mulNat (Nat.sub n ke) pre.s0uI) bw2
  set den2 := DInterval.add bwI (DInterval.mulNat (Nat.sub n ke) pre.a0MaxPt)
  set pu0Lo := SInt.max (DInterval.divPos bw2 den1).lo (DInterval.divPos bwI den2).lo
  have hbw_nf : bwI.lo.neg = false ∧ bwI.hi.neg = false := ⟨rfl, rfl⟩
  have hpu0_nn : 0 ≤ pu0Lo.toReal := by
    dsimp [pu0Lo]; rw [SInt.toReal_max]
    exact (divPos_lo_nonneg_of_nonneg hbw_nf.1 hbw_nf.2).trans (le_max_right _ _)
  have hpu0_le : pu0Lo.toReal ≤ pu₀ := by
    dsimp [pu0Lo, pu₀]; rw [SInt.toReal_max]
    have hd1 := (DInterval.mem_divPos hden1_pg (DInterval.mem_sq hbw_m)
      (DInterval.mem_add (DInterval.mem_mulNat (Nat.sub n ke) hs0u_m) (DInterval.mem_sq hbw_m))).1
    have hd2 := (DInterval.mem_divPos hden2_pg hbw_m
      (DInterval.mem_add hbw_m (DInterval.mem_mulNat (Nat.sub n ke) hpre.a0Max_m))).1
    exact max_le_max hd1 hd2
  set oneMRwHi := DInterval.sub (DInterval.ofNat 1) (ptDI rwLo)
  set facLo := (DInterval.sub (DInterval.ofNat 1) (DInterval.pow oneMRwHi ke)).lo
  have hfac_le : facLo.toReal ≤ 1 - (1 - rwLo.toReal) ^ ke :=
    (DInterval.mem_sub h1_m (DInterval.mem_pow (DInterval.mem_sub h1_m (ptDI_mem_self rwLo)) ke)).1
  have h1mr_pow_le1 : (1 - rwLo.toReal) ^ ke ≤ 1 :=
    pow_le_one₀ (by linarith [hrw_spec.2.1]) (by linarith [hrw_spec.1])
  have hfac_nn : 0 ≤ 1 - (1 - rwLo.toReal) ^ ke := by linarith
  have hw_m := (DInterval.mem_mul (ptDI_mem_self facLo) (ptDI_mem_self pu0Lo)).1
  have hprod_le : facLo.toReal * pu0Lo.toReal ≤ (1 - (1 - rwLo.toReal) ^ ke) * pu₀ := by
    calc
      facLo.toReal * pu0Lo.toReal ≤ (1 - (1 - rwLo.toReal) ^ ke) * pu0Lo.toReal :=
        mul_le_mul_of_nonneg_right hfac_le hpu0_nn
      _ ≤ (1 - (1 - rwLo.toReal) ^ ke) * pu₀ :=
        mul_le_mul_of_nonneg_left hpu0_le hfac_nn
  exact hw_m.trans (hprod_le.trans hsev)

private theorem evalOutVec11To16DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n ke outCode q0Code : Nat} (hke_le : ke ≤ n)
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {lkLo : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v ∧
      (pre.verts.get v).s0.mem (vS0 v) ∧ (pre.verts.get v).s1.mem (vS1 v) ∧
      (pre.verts.get v).m0.mem (vM0 v) ∧ (pre.verts.get v).m1.mem (vM1 v))
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalOutVec11To16DI pre ke uuI outCode q0Code = some lkLo) :
    (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)} := by
  unfold evalOutVec11To16DI at h
  rw [hpre.hn_eq] at h
  obtain ⟨hg_ke, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨bwU, hbw_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨⟨bI, c2I, c0I⟩, hqc_eq, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  obtain ⟨hden_g, h4⟩ := guard_cond_eq_some h3; clear h3
  simp only [Bool.and_eq_true] at hg_ke hden_g
  rcases hg_ke with ⟨⟨hke2_b, _⟩, _⟩
  rcases hden_g with ⟨hden1_pg, hden2_pg⟩
  have hke2 : 2 ≤ ke := Nat.le_of_ble_eq_true hke2_b
  obtain ⟨hbw_v, hbw_pos⟩ := out2OfKBws5To9_spec (listGetOpt_mem hbw_get)
  set B := bwU.toReal
  set bwI := DInterval.ofURat bwU
  have hbw_m : bwI.mem B := DInterval.mem_ofURat hbw_v
  set a1M := pre.a1MaxPt.lo.toReal
  set b_th := (u_hi + B + ((ke : ℝ) - 2) * a1M) / 2
  have hke2_cast : ((Nat.sub ke 2 : ℕ) : ℝ) = (ke : ℝ) - 2 := by simpa using Nat.cast_sub hke2
  set bReqI := DInterval.divNat
    (DInterval.add (DInterval.add uuI bwI) (DInterval.mulNat (Nat.sub ke 2) pre.a1MaxPt)) 2
  set dU1I := DInterval.neg bReqI
  have hbReq_m : bReqI.mem b_th := by
    have hsum_m : (DInterval.add (DInterval.add uuI bwI) (DInterval.mulNat (Nat.sub ke 2) pre.a1MaxPt)).mem
        (u_hi + B + ((ke : ℝ) - 2) * a1M) := by
      dsimp [a1M]
      rw [← hke2_cast]
      exact DInterval.mem_add (DInterval.mem_add huu_m hbw_m)
        (DInterval.mem_mulNat (Nat.sub ke 2) hpre.a1Max_m)
    exact DInterval.mem_divNat hsum_m (by decide : 0 < 2)
  have hdU1_m : dU1I.mem (-b_th) := DInterval.mem_neg hbReq_m
  set rGuessPt := ptDI (DInterval.neg (DInterval.divPos pre.s1mI pre.a1MaxPt)).lo
  set rIdx := Nat.mod (Nat.sub outCode 11) 3
  set rPt : DInterval :=
    if Nat.beq rIdx 0 then ptDI (DInterval.mul rGuessPt (DInterval.ofURat ⟨23, 20⟩)).lo
    else if Nat.beq rIdx 1 then rGuessPt
    else ptDI (DInterval.divNat (DInterval.add rGuessPt (ptDI dU1I.lo)) 2).lo
  have hrPt_m : rPt.mem rPt.lo.toReal := by
    dsimp [rPt]
    split_ifs <;> exact ptDI_mem_self _
  set r_pt := rPt.lo.toReal
  obtain ⟨hrd_lt, hdR_lt, hb_m, hc2_m, hc0_m⟩ :=
    quasiconcaveCubicCoeffs5To9DI_sound hqc_eq hrPt_m hdU1_m hpre.a1Max_m
  -- Single-copy quasiconcave cubic upper bound on `ν₁(Iic b_th)`:
  have hqc_prob := prob_le_quasiconcave_cubic (μ := Mixture.positiveSignNoise P) measurable_id
    (Mixture.signNoises_integrable hP).2 (Mixture.signNoises_integrable_sq hP).2
    (Mixture.signNoises_integrable_cube hP).2 (Mixture.signNoises_centered hP).2
    hrd_lt hdR_lt (hpre.b1.mono fun x hx => (neg_le_neg hpre.a1_in.2).trans hx)
  dsimp only at hqc_prob
  rw [neg_neg] at hqc_prob
  set inv_d := 1 / (-b_th - r_pt) ^ 2
  set inv_R := 1 / (a1M - r_pt) ^ 2
  set B_qc := (inv_d - inv_R) / (a1M - -b_th)
  set A_qc := inv_d + B_qc * -b_th
  set qHiVerts := Grid16.map (fun v =>
    (DInterval.add (DInterval.add (DInterval.mul bI v.m1) (DInterval.mul c2I v.s1)) c0I).hi) pre.verts
  set q_bound := ∑ v : Fin 4 × Fin 4, w v * (qHiVerts.get v).toReal
  have hq_le : (Mixture.positiveSignNoise P).real (Iic b_th) ≤ q_bound := by
    have hset : (Iic b_th : Set ℝ) = {x : ℝ | x ≤ b_th} := rfl
    rw [hset]
    dsimp only [id] at hqc_prob
    refine hqc_prob.trans ?_
    have hc0_sum : A_qc * r_pt ^ 2 = ∑ v : Fin 4 × Fin 4, w v * (A_qc * r_pt ^ 2) := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hlin_eq :
        B_qc * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) +
          (A_qc + 2 * B_qc * r_pt) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
          A_qc * r_pt ^ 2 =
        ∑ v : Fin 4 × Fin 4, w v *
          (B_qc * vM1 v + (A_qc + 2 * B_qc * r_pt) * vS1 v + A_qc * r_pt ^ 2) := by
      conv_lhs => rw [hm1_eq, hs1_eq, hc0_sum]
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hlin_eq]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    rw [Grid16.get_map]
    exact (DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul hb_m (hv_mem v).2.2.2.2.2)
        (DInterval.mem_mul hc2_m (hv_mem v).2.2.2.1))
      hc0_m).2
  obtain ⟨s0l, s0u, hs0l0, _, hs0u_m, hs₀⟩ := hpre.s0_in
  have hs0u_nn : 0 ≤ s0u := hs0l0.trans (hs₀.1.trans hs₀.2)
  have htwo := prob_commonNoiseSum_gt_ge_two_copies
    (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
    (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_centered hP).1
    hpre.a0Max_nn hpre.a1Max_nn hs0u_nn hs₀.2
    (hpre.b0.mono fun x hx => hx.trans hpre.a0_in.2)
    (hpre.b1.mono fun x hx => (neg_le_neg hpre.a1_in.2).trans hx)
    hke2 hke_le hbw_pos hu hq_le
  dsimp only at htwo
  set pu₀ := max (B ^ 2 / ((n - ke : ℕ) * s0u + B ^ 2))
    (B / (B + (n - ke : ℕ) * pre.a0MaxPt.lo.toReal))
  set bw2 := DInterval.sq bwI
  set den1 := DInterval.add (DInterval.mulNat (Nat.sub n ke) pre.s0uI) bw2
  set den2 := DInterval.add bwI (DInterval.mulNat (Nat.sub n ke) pre.a0MaxPt)
  set pu0Lo := SInt.max (DInterval.divPos bw2 den1).lo (DInterval.divPos bwI den2).lo
  set pu0Pt := ptDI pu0Lo
  have hbw_nf : bwI.lo.neg = false ∧ bwI.hi.neg = false := ⟨rfl, rfl⟩
  have hpu0_nn : 0 ≤ pu0Lo.toReal := by
    dsimp [pu0Lo]; rw [SInt.toReal_max]
    exact (divPos_lo_nonneg_of_nonneg hbw_nf.1 hbw_nf.2).trans (le_max_right _ _)
  have hpu0_le : pu0Lo.toReal ≤ pu₀ := by
    dsimp [pu0Lo, pu₀]; rw [SInt.toReal_max]
    have hd1 := (DInterval.mem_divPos hden1_pg (DInterval.mem_sq hbw_m)
      (DInterval.mem_add (DInterval.mem_mulNat (Nat.sub n ke) hs0u_m) (DInterval.mem_sq hbw_m))).1
    have hd2 := (DInterval.mem_divPos hden2_pg hbw_m
      (DInterval.mem_add hbw_m (DInterval.mem_mulNat (Nat.sub n ke) hpre.a0Max_m))).1
    exact max_le_max hd1 hd2
  by_cases hke3 : Nat.ble 3 ke = true
  · simp only [hke3, ↓reduceIte, Grid16.forceSInt_eq, Option.some.injEq] at h4
    rw [← h4]
    have hv_le : (∑ v : Fin 4 × Fin 4, w v *
        ((Grid16.map (fun qv => (DInterval.mul pu0Pt (ptDI (concaveF2Lo5To9DI qv))).lo) qHiVerts).get v).toReal) ≤
        pu0Lo.toReal * concaveF2 q_bound := by
      calc
        _ ≤ ∑ v : Fin 4 × Fin 4, w v * (pu0Lo.toReal * concaveF2 (qHiVerts.get v).toReal) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
          rw [Grid16.get_map]
          have hm := (DInterval.mem_mul (ptDI_mem_self pu0Lo)
            (ptDI_mem_self (concaveF2Lo5To9DI (qHiVerts.get v)))).1
          exact hm.trans (mul_le_mul_of_nonneg_left (concaveF2Lo5To9DI_sound le_rfl) hpu0_nn)
        _ = pu0Lo.toReal * (∑ v : Fin 4 × Fin 4, w v * concaveF2 (qHiVerts.get v).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ pu0Lo.toReal * concaveF2 q_bound :=
          mul_le_mul_of_nonneg_left (concaveF2_sum_le hw_nn hw_sum) hpu0_nn
    rcases le_or_gt 0 (concaveF2 q_bound) with hcf_nn | hcf_neg
    · refine hv_le.trans ?_
      calc
        pu0Lo.toReal * concaveF2 q_bound ≤ pu₀ * concaveF2 q_bound :=
          mul_le_mul_of_nonneg_right hpu0_le hcf_nn
        _ = concaveF2 q_bound * pu₀ := mul_comm _ _
        _ ≤ _ := htwo.2 (Nat.le_of_ble_eq_true hke3)
    · exact hv_le.trans ((mul_nonpos_of_nonneg_of_nonpos hpu0_nn hcf_neg.le).trans measureReal_nonneg)
  · have hke3_f := Bool.eq_false_iff.mpr hke3
    simp only [hke3_f, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨hq0_lt_b, h5⟩ := guard_cond_eq_some h4; clear h4
    simp only [Grid16.forceSInt_eq, Option.some.injEq] at h5
    have hke_eq2 : ke = 2 := by
      have hnot3 : ¬ (3 ≤ ke) := fun h3 => hke3 (Nat.ble_eq.mpr h3)
      omega
    have hq0_lt : q0Code < 4096 := Nat.blt_eq.mp hq0_lt_b
    set q0U : URat := ⟨q0Code, 4096⟩
    set q₀ := q0U.toReal
    have hq0_v : q0U.valid = true := rfl
    have hq0_m : (DInterval.ofURat q0U).mem q₀ := DInterval.mem_ofURat hq0_v
    have hq0_le1 : q₀ ≤ 1 := by
      dsimp [q₀, q0U, URat.toReal]
      rw [div_le_one (by norm_num)]
      exact_mod_cast hq0_lt.le
    have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    set omq0 := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q0U)
    set omq0_2 := DInterval.sq omq0
    set twoOmq0 := DInterval.mulNat 2 omq0
    have homq0_m : omq0.mem (1 - q₀) := DInterval.mem_sub h1_m hq0_m
    have homq0_2_m : omq0_2.mem ((1 - q₀) ^ 2) := DInterval.mem_sq homq0_m
    have h2omq0_m : twoOmq0.mem (2 * (1 - q₀)) := by simpa using DInterval.mem_mulNat 2 homq0_m
    set T_tan := (1 - q₀) ^ 2 - 2 * (1 - q₀) * (q_bound - q₀)
    rw [← h5]
    have hv_le : (∑ v : Fin 4 × Fin 4, w v *
        ((Grid16.map (fun qv =>
          (DInterval.mul pu0Pt (DInterval.sub omq0_2 (DInterval.mul twoOmq0
            (DInterval.sub (ptDI qv) (DInterval.ofURat q0U))))).lo) qHiVerts).get v).toReal) ≤
        pu0Lo.toReal * T_tan := by
      have haff_sum : (∑ v : Fin 4 × Fin 4, w v *
          ((1 - q₀) ^ 2 - 2 * (1 - q₀) * ((qHiVerts.get v).toReal - q₀))) = T_tan := by
        have hc_sum : ((1 - q₀) ^ 2 + 2 * (1 - q₀) * q₀) =
            ∑ v : Fin 4 × Fin 4, w v * ((1 - q₀) ^ 2 + 2 * (1 - q₀) * q₀) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        have hqb_eq : q_bound = ∑ v : Fin 4 × Fin 4, w v * (qHiVerts.get v).toReal := rfl
        dsimp [T_tan]
        rw [show (1 - q₀) ^ 2 - 2 * (1 - q₀) * (q_bound - q₀) =
            ((1 - q₀) ^ 2 + 2 * (1 - q₀) * q₀) - 2 * (1 - q₀) * q_bound by ring,
          hc_sum, hqb_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      calc
        _ ≤ ∑ v : Fin 4 × Fin 4, w v *
              (pu0Lo.toReal * ((1 - q₀) ^ 2 - 2 * (1 - q₀) * ((qHiVerts.get v).toReal - q₀))) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
          rw [Grid16.get_map]
          exact (DInterval.mem_mul (ptDI_mem_self pu0Lo)
            (DInterval.mem_sub homq0_2_m
              (DInterval.mem_mul h2omq0_m (DInterval.mem_sub (ptDI_mem_self _) hq0_m)))).1
        _ = pu0Lo.toReal *
              (∑ v : Fin 4 × Fin 4, w v *
                ((1 - q₀) ^ 2 - 2 * (1 - q₀) * ((qHiVerts.get v).toReal - q₀))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ = pu0Lo.toReal * T_tan := by rw [haff_sum]
    rcases le_or_gt 0 T_tan with hT_nn | hT_neg
    · refine hv_le.trans ?_
      calc
        pu0Lo.toReal * T_tan ≤ pu₀ * T_tan := mul_le_mul_of_nonneg_right hpu0_le hT_nn
        _ = T_tan * pu₀ := mul_comm _ _
        _ ≤ _ := htwo.1 hke_eq2 hq0_le1
    · exact hv_le.trans ((mul_nonpos_of_nonneg_of_nonpos hpu0_nn hT_neg.le).trans measureReal_nonneg)

private theorem evalOutVec17To22DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n ke outCode : Nat}
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {lkLo : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (hvj_spec : ∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
      j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v))
    (hm3_spec : ∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
      j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v))
    (hm4_spec : ∀ {ke : Nat} {m4Hi : Grid16 SInt}, listGetOpt pre.m4VertsHi ke = some m4Hi →
      ke ≤ n ∧
      (∫ ω, commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2) ^ 4
        ∂Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n) ≤
        ∑ v, w v * (m4Hi.get v).toReal)
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalOutVec17To22DI pre ke uuI outCode = some lkLo) :
    (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)} := by
  unfold evalOutVec17To22DI at h
  obtain ⟨aqU, haq_get, h1⟩ := Option.bind_eq_some_iff.mp h; clear h
  obtain ⟨m4Hi, hm4_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨m3K, hm3_get, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  obtain ⟨vkK, hvk_get, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
  obtain ⟨hg_pos, h5⟩ := guard_cond_eq_some h4; clear h4
  simp only [forceHighDI_eq, Grid16.forceSInt_eq, Option.some.injEq] at h5
  simp only [Bool.and_eq_true] at hg_pos
  rcases hg_pos with ⟨⟨haq_pg, hden_pg⟩, _⟩
  have haq_v := outQuarticAqs5To9_valid (listGetOpt_mem haq_get)
  set a := aqU.toReal
  set aqI := DInterval.ofURat aqU
  have haq_m : aqI.mem a := DInterval.mem_ofURat haq_v
  have ha_pos : 0 < a := ((DInterval.posGuard_iff aqI).mp haq_pg).trans_le haq_m.1
  obtain ⟨hke_le, hm4_le⟩ := hm4_spec hm4_get
  obtain ⟨_, hm3_m⟩ := hm3_spec hm3_get
  obtain ⟨_, hvk_m⟩ := hvj_spec hvk_get
  obtain ⟨K_hi, hK_le, hKhi_m⟩ := kQuarticHi5To9I_mem
  set aq2 := DInterval.sq aqI
  set aq3 := DInterval.mul aq2 aqI
  set aq4 := DInterval.sq aq2
  set den := DInterval.mul kQuarticHi5To9I aq4
  have haq2_m : aq2.mem (a ^ 2) := DInterval.mem_sq haq_m
  have haq3_m : aq3.mem (a ^ 3) := by
    simpa [show a ^ 2 * a = a ^ 3 by ring] using DInterval.mem_mul haq2_m haq_m
  have haq4_m : aq4.mem (a ^ 4) := by
    simpa [show (a ^ 2) ^ 2 = a ^ 4 by ring] using DInterval.mem_sq haq2_m
  have hden_m : den.mem (K_hi * a ^ 4) := DInterval.mem_mul hKhi_m haq4_m
  have hKa4_pos : 0 < outgoingQuarticK * a ^ 4 := mul_pos outgoingQuarticK_pos (pow_pos ha_pos 4)
  have hKhia4_pos : 0 < K_hi * a ^ 4 :=
    hKa4_pos.trans_le (mul_le_mul_of_nonneg_right hK_le (pow_pos ha_pos 4).le)
  -- Moments of `W_ke` up to order 4:
  obtain ⟨O₀, hO₀_nn, _, _, hout0⟩ := hpre.o0_bounds
  obtain ⟨O₁, hO₁_nn, _, _, hout1⟩ := hpre.o1_bounds
  set A_bdd := max (max O₀ a₀) (max O₁ a₁)
  have hA_nn : 0 ≤ A_bdd := hO₀_nn.trans ((le_max_left _ _).trans (le_max_left _ _))
  have habs0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A_bdd := by
    filter_upwards [hout0, hpre.b0] with x hx1 hx2
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : O₀ ≤ A_bdd := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    · exact hx2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have habs1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A_bdd := by
    filter_upwards [hpre.b1, hout1] with x hx1 hx2
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : a₁ ≤ A_bdd := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    · exact hx2.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hW_int, hW1_eq, hW2_eq, hW3_eq, _⟩ := commonNoiseSum_moments_up_to_four
    (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) hA_nn habs0 habs1
    (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 n ke hke_le
  let μ := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω => commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) ke
  have hq_prob := prob_gt_ge_outgoingQuartic (μ := μ) hWm (fun p _ => hW_int p) u_hi ha_pos
  have hmono_u : μ.real {ω | u_hi < W ω} ≤ μ.real {ω | u < W ω} :=
    measureReal_mono fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; linarith
  -- Expand `∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ`:
  have hG_eq : (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) =
      -(∫ ω, W ω ^ 4 ∂μ) + 4 * u_hi * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
        (3 * a ^ 2 - 6 * u_hi ^ 2) * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
          (ke : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)) +
        (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) := by
    have hW1 : Integrable W μ := (hW_int 1).congr (Filter.Eventually.of_forall fun ω => pow_one (W ω))
    have hexp : (fun ω => outgoingQuarticG a (W ω - u_hi)) =
        fun ω =>
          (((-1 : ℝ) * W ω ^ 4 + (4 * u_hi) * W ω ^ 3) +
            (3 * a ^ 2 - 6 * u_hi ^ 2) * W ω ^ 2) +
          ((4 * u_hi ^ 3 - 6 * a ^ 2 * u_hi + 2 * a ^ 3) * W ω +
            (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi)) := by
      funext ω; unfold outgoingQuarticG; ring
    have hi4 := (hW_int 4).const_mul (-1 : ℝ)
    have hi3 := (hW_int 3).const_mul (4 * u_hi)
    have hi2 := (hW_int 2).const_mul (3 * a ^ 2 - 6 * u_hi ^ 2)
    have hi1 := hW1.const_mul (4 * u_hi ^ 3 - 6 * a ^ 2 * u_hi + 2 * a ^ 3)
    have hi0 := integrable_const (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) (μ := μ)
    have hi43 : Integrable (fun ω => (-1 : ℝ) * W ω ^ 4 + (4 * u_hi) * W ω ^ 3) μ := hi4.add hi3
    have hi432 : Integrable (fun ω => ((-1 : ℝ) * W ω ^ 4 + (4 * u_hi) * W ω ^ 3) +
        (3 * a ^ 2 - 6 * u_hi ^ 2) * W ω ^ 2) μ := hi43.add hi2
    have hi10 : Integrable (fun ω => (4 * u_hi ^ 3 - 6 * a ^ 2 * u_hi + 2 * a ^ 3) * W ω +
        (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi)) μ := hi1.add hi0
    rw [hexp, integral_add hi432 hi10, integral_add hi43 hi2, integral_add hi4 hi3,
      integral_add hi1 hi0, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hW1_eq, hW2_eq, hW3_eq, integral_const, probReal_univ, one_smul]
    ring
  set u2 := DInterval.sq uuI
  set u4 := DInterval.sq u2
  set cV := DInterval.sub (DInterval.mulNat 3 aq2) (DInterval.mulNat 6 u2)
  set c0 := DInterval.sub
    (DInterval.add (DInterval.neg u4) (DInterval.mulNat 3 (DInterval.mul aq2 u2)))
    (DInterval.mulNat 2 (DInterval.mul aq3 uuI))
  set fourU := DInterval.mulNat 4 uuI
  have hu2_m : u2.mem (u_hi ^ 2) := DInterval.mem_sq huu_m
  have hu4_m : u4.mem (u_hi ^ 4) := by
    simpa [show (u_hi ^ 2) ^ 2 = u_hi ^ 4 by ring] using DInterval.mem_sq hu2_m
  have hcV_m : cV.mem (3 * a ^ 2 - 6 * u_hi ^ 2) :=
    DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 haq2_m)
      (by simpa using DInterval.mem_mulNat 6 hu2_m)
  have hc0_m : c0.mem (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) := by
    have ht1 : (DInterval.mulNat 3 (DInterval.mul aq2 u2)).mem (3 * a ^ 2 * u_hi ^ 2) := by
      simpa [mul_assoc] using DInterval.mem_mulNat 3 (DInterval.mem_mul haq2_m hu2_m)
    have ht2 : (DInterval.mulNat 2 (DInterval.mul aq3 uuI)).mem (2 * a ^ 3 * u_hi) := by
      simpa [mul_assoc] using DInterval.mem_mulNat 2 (DInterval.mem_mul haq3_m huu_m)
    exact DInterval.mem_sub (DInterval.mem_add (DInterval.mem_neg hu4_m) ht1) ht2
  have h4u_m : fourU.mem (4 * u_hi) := by simpa using DInterval.mem_mulNat 4 huu_m
  let N_vert : Fin 4 × Fin 4 → ℝ := fun v =>
    (-(m4Hi.get v).toReal + 4 * u_hi * ((n - ke : ℕ) * vM0 v + (ke : ℝ) * vM1 v)) +
      ((3 * a ^ 2 - 6 * u_hi ^ 2) * ((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) +
        (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi))
  have hN_sum_le : (∑ v : Fin 4 × Fin 4, w v * N_vert v) ≤ ∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ := by
    have hc0_sum : (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) =
        ∑ v : Fin 4 × Fin 4, w v * (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hM3_comb : (n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) =
        ∑ v : Fin 4 × Fin 4, w v * ((n - ke : ℕ) * vM0 v + (ke : ℝ) * vM1 v) := by
      rw [hm0_eq, hm1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hVk_comb : (n - ke : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        (ke : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
        ∑ v : Fin 4 × Fin 4, w v * ((n - ke : ℕ) * vS0 v + (ke : ℝ) * vS1 v) := by
      rw [hs0_eq, hs1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hsum_id : (∑ v : Fin 4 × Fin 4, w v * N_vert v) =
        -(∑ v : Fin 4 × Fin 4, w v * (m4Hi.get v).toReal) +
          4 * u_hi * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
            (ke : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)) +
          (3 * a ^ 2 - 6 * u_hi ^ 2) * ((n - ke : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
            (ke : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)) +
          (-u_hi ^ 4 + 3 * a ^ 2 * u_hi ^ 2 - 2 * a ^ 3 * u_hi) := by
      rw [hM3_comb, hVk_comb, hc0_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by dsimp [N_vert]; ring
    rw [hsum_id, hG_eq]
    linarith [hm4_le]
  rw [← h5]
  have hv_le : (∑ v : Fin 4 × Fin 4, w v *
      ((Grid16.zipWith3 (fun m4 m3 vk =>
        let numIv := DInterval.add
          (DInterval.add (DInterval.neg (ptDI m4)) (DInterval.mul fourU m3))
          (DInterval.add (DInterval.mul cV vk) c0)
        (divIccPosDI numIv den).lo) m4Hi m3K vkK).get v).toReal) ≤
      (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) / (K_hi * a ^ 4) := by
    calc
      _ ≤ ∑ v : Fin 4 × Fin 4, w v * (N_vert v / (K_hi * a ^ 4)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
        rw [Grid16.get_zipWith3]
        have hnum_m : (DInterval.add
            (DInterval.add (DInterval.neg (ptDI (m4Hi.get v))) (DInterval.mul fourU (m3K.get v)))
            (DInterval.add (DInterval.mul cV (vkK.get v)) c0)).mem (N_vert v) :=
          DInterval.mem_add
            (DInterval.mem_add (DInterval.mem_neg (ptDI_mem_self _)) (DInterval.mem_mul h4u_m (hm3_m v)))
            (DInterval.mem_add (DInterval.mem_mul hcV_m (hvk_m v)) hc0_m)
        exact (mem_divIccPosDI hden_pg hnum_m hden_m).1
      _ = (∑ v : Fin 4 × Fin 4, w v * N_vert v) / (K_hi * a ^ 4) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => (mul_div_assoc _ _ _).symm
      _ ≤ (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) / (K_hi * a ^ 4) :=
        div_le_div_of_nonneg_right hN_sum_le hKhia4_pos.le
  rcases le_or_gt 0 (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) with hE_nn | hE_neg
  · refine hv_le.trans ?_
    have hd_le : (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) / (K_hi * a ^ 4) ≤
        (∫ ω, outgoingQuarticG a (W ω - u_hi) ∂μ) / (outgoingQuarticK * a ^ 4) :=
      div_le_div_of_nonneg_left hE_nn hKa4_pos
        (mul_le_mul_of_nonneg_right hK_le (pow_pos ha_pos 4).le)
    exact hd_le.trans (hq_prob.trans hmono_u)
  · exact hv_le.trans ((div_nonpos_of_nonpos_of_nonneg hE_neg.le hKhia4_pos.le).trans measureReal_nonneg)

theorem evalOutVecLo5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n ke outCode q0Code : Nat} (hke_le : ke ≤ n)
    {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval} {lkLo : Grid16 SInt}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hv_mem : ∀ v, 0 ≤ vS0 v ∧ 0 ≤ vS1 v ∧
      (pre.verts.get v).s0.mem (vS0 v) ∧ (pre.verts.get v).s1.mem (vS1 v) ∧
      (pre.verts.get v).m0.mem (vM0 v) ∧ (pre.verts.get v).m1.mem (vM1 v))
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (hvj_spec : ∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
      j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v))
    (hvjm_spec : ∀ {j : Nat} {vmI : DInterval}, listGetOpt pre.vjM j = some vmI →
      j ≤ n ∧ ∃ vm ≥ 0, vmI.mem vm)
    (hvjh_spec : ∀ {j : Nat} {vh : SInt}, listGetOpt pre.vjHi j = some vh →
      j ≤ n ∧ 0 ≤ vh.toReal ∧
      (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ vh.toReal)
    (hm3_spec : ∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
      j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v))
    (hm4_spec : ∀ {ke : Nat} {m4Hi : Grid16 SInt}, listGetOpt pre.m4VertsHi ke = some m4Hi →
      ke ≤ n ∧
      (∫ ω, commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2) ^ 4
        ∂Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n) ≤
        ∑ v, w v * (m4Hi.get v).toReal)
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi)
    (h : evalOutVecLo5To9DI pre ke uuI outCode q0Code = some lkLo) :
    (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n ke (fun i => (ω i).1) (fun i => (ω i).2)} := by
  unfold evalOutVecLo5To9DI at h
  by_cases hc0 : Nat.beq outCode 0 = true
  · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [Grid16.get_const, SInt.toReal_zero, mul_zero, Finset.sum_const_zero]
    exact measureReal_nonneg
  · have hc0_f := Bool.eq_false_iff.mpr hc0
    simp only [hc0_f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hc16 : (Nat.ble 1 outCode && Nat.ble outCode 6) = true
    · simp only [hc16, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hc16
      exact evalOutVec1To6DI_sound hP (Nat.le_of_ble_eq_true hc16.2) hpre hw_nn hw_sum
        hs0_eq hs1_eq hm0_eq hm1_eq hvj_spec hvjm_spec hvjh_spec hm3_spec huu_m hu h
    · have hc16_f := Bool.eq_false_iff.mpr hc16
      simp only [hc16_f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc710 : (Nat.ble 7 outCode && Nat.ble outCode 10) = true
      · simp only [hc710, ↓reduceIte] at h
        exact evalOutVec7To10DI_sound hP hke_le hpre hw_sum huu_m hu h
      · have hc710_f := Bool.eq_false_iff.mpr hc710
        simp only [hc710_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc1116 : (Nat.ble 11 outCode && Nat.ble outCode 16) = true
        · simp only [hc1116, ↓reduceIte] at h
          exact evalOutVec11To16DI_sound hP hke_le hpre hw_nn hw_sum hv_mem hs1_eq hm1_eq huu_m hu h
        · have hc1116_f := Bool.eq_false_iff.mpr hc1116
          simp only [hc1116_f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hc1722 : (Nat.ble 17 outCode && Nat.ble outCode 22) = true
          · simp only [hc1722, ↓reduceIte] at h
            exact evalOutVec17To22DI_sound hP hpre hw_nn hw_sum hs0_eq hs1_eq hm0_eq hm1_eq
              hvj_spec hm3_spec hm4_spec huu_m hu h
          · have hc1722_f := Bool.eq_false_iff.mpr hc1722
            simp [hc1722_f] at h

/-! ## 5. Packed `uStream` Decoder & Lagrangian Vertex Check (`verifyAllKUStream5To9DI_sound`) -/

private theorem evalIncomingSumLoopDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n ke : Nat} {a₀ a₁ u_hi u : ℝ} {pre : CellCountPrecompDI} {uuI : DInterval}
    {w vS0 vS1 vM0 vM1 : Fin 4 × Fin 4 → ℝ}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1)
    (hs0_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vS0 v)
    (hs1_eq : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vS1 v)
    (hm0_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) = ∑ v, w v * vM0 v)
    (hm1_eq : (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) = ∑ v, w v * vM1 v)
    (hvj_spec : ∀ {j : Nat} {vjV : Grid16 DInterval}, listGetOpt pre.vjVerts j = some vjV →
      j ≤ n ∧ ∀ v, (vjV.get v).mem ((n - j : ℕ) * vS0 v + (j : ℝ) * vS1 v))
    (hvjm_spec : ∀ {j : Nat} {vmI : DInterval}, listGetOpt pre.vjM j = some vmI →
      j ≤ n ∧ ∃ vm ≥ 0, vmI.mem vm)
    (hvjh_spec : ∀ {j : Nat} {vh : SInt}, listGetOpt pre.vjHi j = some vh →
      j ≤ n ∧ 0 ≤ vh.toReal ∧
      (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ vh.toReal)
    (hm3_spec : ∀ {j : Nat} {m3J : Grid16 DInterval}, listGetOpt pre.m3Verts j = some m3J →
      j ≤ n ∧ ∀ v, (m3J.get v).mem ((n - j : ℕ) * vM0 v + (j : ℝ) * vM1 v))
    (hmgf1_spec : ∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
      listGetOpt pre.mgf1Table idx = some (some (tU, byJ)) →
      listGetOpt byJ j = some (some facV) →
      tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal))
    (hmgf2_spec : ∀ {idx j : Nat} {tU : URat} {byJ : List (Option (Grid16 SInt))} {facV : Grid16 SInt},
      listGetOpt pre.mgf2Table idx = some (some (tU, byJ)) →
      listGetOpt byJ j = some (some facV) →
      tU.valid = true ∧ j ≤ n ∧
      ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-tU.toReal * d) * (∑ v, w v * (facV.get v).toReal))
    (huu_m : uuI.mem u_hi) (hu : u ≤ u_hi) :
    ∀ (rem j : Nat) (acc outG : Grid16 SInt) (s s' : Nat),
      ke < j →
      evalIncomingSumLoopDI tTree node512 pre ke uuI rem j acc s = some (outG, s') →
      (∑ v : Fin 4 × Fin 4, w v * (acc.get v).toReal) +
        (∑ idx ∈ Finset.Ico j (j + rem),
          signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) idx *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
              {ω | commonNoiseSum n idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u - ((idx : ℝ) - (ke : ℝ))}) ≤
        ∑ v : Fin 4 × Fin 4, w v * (outG.get v).toReal
  | 0, j, acc, outG, s, s', _, h => by
    unfold evalIncomingSumLoopDI at h
    injection h with hpair
    injection hpair with hacc _
    subst hacc
    simp
  | rem + 1, j, acc, outG, s, s', hkj, h => by
    unfold evalIncomingSumLoopDI at h
    obtain ⟨ajHi, haj_eq, h1⟩ := Option.bind_eq_some_iff.mp h; clear h
    obtain ⟨bjI, hbj_get, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
    simp only [Grid16.forceSInt_eq, forceHighNat_eq] at h2
    have haj_s := evalIncJVec5To9DI_sound hP htab hkj hpre hw_nn hw_sum
      hs0_eq hs1_eq hm0_eq hm1_eq hvj_spec hvjm_spec hvjh_spec hm3_spec hmgf1_spec hmgf2_spec
      huu_m hu haj_eq
    have hbj_m := (hpre.bPmf_mem hbj_get).2
    have hp0 : 0 ≤ (P (Ioi (0 : ℝ)) : ℝ) := hpre.pl0.trans hpre.hp.1
    have hp1 : (P (Ioi (0 : ℝ)) : ℝ) ≤ 1 := hpre.hp.2.trans hpre.pu1
    have hbw_nn : 0 ≤ signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j := signBinomWeight_nonneg hp0 hp1 j
    have hbj_hi_nn : 0 ≤ bjI.hi.toReal := hbw_nn.trans hbj_m.2
    set acc' := Grid16.zipWith (fun ac aj => SInt.add ac (DInterval.mul (ptDI bjI.hi) (ptDI aj)).hi) acc ajHi
    have hih := evalIncomingSumLoopDI_sound hP htab hpre hw_nn hw_sum
      hs0_eq hs1_eq hm0_eq hm1_eq hvj_spec hvjm_spec hvjh_spec hm3_spec hmgf1_spec hmgf2_spec
      huu_m hu rem (Nat.add j 1) acc' outG _ s' (by change ke < j + 1; omega) h2
    have hterm_le :
        signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j *
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (ke : ℝ))} ≤
          ∑ v : Fin 4 × Fin 4, w v * (DInterval.mul (ptDI bjI.hi) (ptDI (ajHi.get v))).hi.toReal := by
      calc
        _ ≤ bjI.hi.toReal * (∑ v : Fin 4 × Fin 4, w v * (ajHi.get v).toReal) :=
          mul_le_mul hbj_m.2 haj_s measureReal_nonneg hbj_hi_nn
        _ = ∑ v : Fin 4 × Fin 4, w v * (bjI.hi.toReal * (ajHi.get v).toReal) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ v : Fin 4 × Fin 4, w v * (DInterval.mul (ptDI bjI.hi) (ptDI (ajHi.get v))).hi.toReal := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
          exact (DInterval.mem_mul (ptDI_mem_self _) (ptDI_mem_self _)).2
    have hacc_eq :
        (∑ v : Fin 4 × Fin 4, w v * (acc'.get v).toReal) =
          (∑ v : Fin 4 × Fin 4, w v * (acc.get v).toReal) +
            ∑ v : Fin 4 × Fin 4, w v * (DInterval.mul (ptDI bjI.hi) (ptDI (ajHi.get v))).hi.toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [acc']; rw [Grid16.get_zipWith, SInt.toReal_add]; ring
    have hico_eq : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (Nat.add j 1) (Nat.add j 1 + rem)) := by
      ext idx
      simp only [Finset.mem_Ico, Finset.mem_insert]
      change (j ≤ idx ∧ idx < j + (rem + 1)) ↔ idx = j ∨ (j + 1 ≤ idx ∧ idx < (j + 1) + rem)
      omega
    have hj_not_mem : j ∉ Finset.Ico (Nat.add j 1) (Nat.add j 1 + rem) := by
      simp only [Finset.mem_Ico]; change ¬ (j + 1 ≤ j ∧ _); omega
    rw [hico_eq, Finset.sum_insert hj_not_mem]
    linarith [hih, hacc_eq, hterm_le]

private theorem verifyULeaf5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n k s s' : Nat} (hk : k ≤ n) {a₀ a₁ H u u_l u_u : ℝ}
    {pre : CellCountPrecompDI} {ulI uuI : DInterval}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hu_in : u ∈ Icc u_l u_u) (hul_m : ulI.mem u_l) (huu_m : uuI.mem u_u)
    (h : verifyULeaf5To9DI tTree node512 pre k ulI uuI s = some s') :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000 := by
  unfold verifyULeaf5To9DI at h
  rw [hpre.hn_eq] at h
  dsimp only at h
  rw [forceHighNat_eq, forceHighNat_eq] at h
  obtain ⟨⟨ke, ulePt, uuePt⟩, hmode_eq, h1⟩ := Option.bind_eq_some_iff.mp h; clear h
  dsimp only at h1
  rw [forceHighNat_eq, forceHighDI_eq, forceHighDI_eq, forceHighNat_eq, forceHighNat_eq,
    forceHighNat_eq, forceHighNat_eq] at h1
  obtain ⟨bvec, hbvec_eq, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨⟨incHi, s4⟩, hinc_eq, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  dsimp only at h3
  rw [forceHighNat_eq, forceHighNat_eq, forceHighNat_eq, forceHighNat_eq, forceHighNat_eq] at h3
  obtain ⟨lkLo, hlk_eq, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
  obtain ⟨bkI, hbk_get, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
  rw [forceHighNat_eq, forceHighNat_eq, forceHighNat_eq, forceHighNat_eq] at h5
  obtain ⟨hlag_ok, _⟩ := guard_cond_eq_some h5; clear h5
  have hn_pos : 0 < n := by linarith [hpre.hn5]
  -- 1. Extract shifted `(ke, u_eff, u_le, u_ue)` via `count_phase_shift_modes`:
  have hmodes := count_phase_shift_modes hk hku hu_in
  have hmode_spec : ke ≤ n ∧ ∃ u_eff u_le u_ue : ℝ,
      u_eff ∈ Icc u_le u_ue ∧ ulePt.mem u_le ∧ uuePt.mem u_ue ∧
      (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (ke : ℝ) + u_eff := by
    dsimp only [readBits5To9] at hmode_eq
    have h1_m : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    by_cases hm0 : Nat.beq (Nat.mod s (Nat.shiftLeft 1 2)) 0 = true
    · simp only [hm0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmode_eq
      rcases hmode_eq with ⟨rfl, rfl, rfl⟩
      exact ⟨hk, u, ulI.lo.toReal, uuI.hi.toReal,
        ⟨hul_m.1.trans hu_in.1, hu_in.2.trans huu_m.2⟩,
        ptDI_mem_self _, ptDI_mem_self _, hku⟩
    · have hm0_f := Bool.eq_false_iff.mpr hm0
      simp only [hm0_f, Bool.false_eq_true, ↓reduceIte] at hmode_eq
      by_cases hm1 : Nat.beq (Nat.mod s (Nat.shiftLeft 1 2)) 1 = true
      · simp only [hm1, ↓reduceIte] at hmode_eq
        by_cases hk1_b : Nat.ble 1 k = true
        · simp only [hk1_b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmode_eq
          rcases hmode_eq with ⟨rfl, rfl, rfl⟩
          obtain ⟨hke_n, hu_sh, hz_sh⟩ := hmodes.2.1 (Nat.le_of_ble_eq_true hk1_b)
          exact ⟨hke_n, u + 1, ulI.lo.toReal + 1, uuI.hi.toReal + 1,
            ⟨by linarith [hul_m.1, hu_sh.1], by linarith [hu_sh.2, huu_m.2]⟩,
            DInterval.mem_add (ptDI_mem_self _) h1_m,
            DInterval.mem_add (ptDI_mem_self _) h1_m, hz_sh⟩
        · have hk1_f := Bool.eq_false_iff.mpr hk1_b
          simp [hk1_f] at hmode_eq
      · have hm1_f := Bool.eq_false_iff.mpr hm1
        simp only [hm1_f, Bool.false_eq_true, ↓reduceIte] at hmode_eq
        by_cases hm2 : Nat.beq (Nat.mod s (Nat.shiftLeft 1 2)) 2 = true
        · simp only [hm2, ↓reduceIte] at hmode_eq
          by_cases hkn_b : Nat.ble (Nat.add k 1) n = true
          · simp only [hkn_b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmode_eq
            rcases hmode_eq with ⟨rfl, rfl, rfl⟩
            obtain ⟨hke_n, hu_sh, hz_sh⟩ := hmodes.2.2 (Nat.le_of_ble_eq_true hkn_b)
            exact ⟨hke_n, u - 1, ulI.lo.toReal - 1, uuI.hi.toReal - 1,
              ⟨by linarith [hul_m.1, hu_sh.1], by linarith [hu_sh.2, huu_m.2]⟩,
              DInterval.mem_sub (ptDI_mem_self _) h1_m,
              DInterval.mem_sub (ptDI_mem_self _) h1_m, hz_sh⟩
          · have hkn_f := Bool.eq_false_iff.mpr hkn_b
            simp [hkn_f] at hmode_eq
        · have hm2_f := Bool.eq_false_iff.mpr hm2
          simp only [hm2_f, Bool.false_eq_true, ↓reduceIte] at hmode_eq
          cases hmode_eq
  obtain ⟨hke_le, u_eff, u_le, u_ue, hu_eff_in, hule_m, huue_m, hke_u⟩ := hmode_spec
  -- 2. Unpack `hpre.trap4D` and assemble `F_raw`:
  obtain ⟨w, vS0, vS1, vM0, vM1, H_rho_mu, H_def_mu, hw_nn, hw_sum, hv_mem,
    hs0_eq, hs1_eq, hm0_eq, hm1_eq, hrVerts_le, _,
    hHrho_np, hHrho_le, hHdef_np, hHdef_le,
    hvj_spec, hvjm_spec, hvjh_spec, hm3_spec, hm4_spec, hmgf1_spec, hmgf2_spec⟩ := hpre.trap4D
  have hb_s := evalBaseVec5To9DI_sound hP htab hpre hw_nn hw_sum hv_mem hs0_eq hs1_eq
    hule_m hu_eff_in.1 hbvec_eq
  have hinc_s := evalIncomingSumLoopDI_sound hP htab hpre hw_nn hw_sum
    hs0_eq hs1_eq hm0_eq hm1_eq hvj_spec hvjm_spec hvjh_spec hm3_spec hmgf1_spec hmgf2_spec
    huue_m hu_eff_in.2 (Nat.sub n ke) (Nat.add ke 1) (Grid16.const SInt.zero) incHi _ s4
    (by change ke < ke + 1; omega) hinc_eq
  simp only [Grid16.get_const, SInt.toReal_zero, mul_zero, Finset.sum_const_zero, zero_add] at hinc_s
  have hico_eq : Finset.Ico (Nat.add ke 1) (Nat.add ke 1 + Nat.sub n ke) = Finset.Ico (ke + 1) (n + 1) := by
    congr 1; change (ke + 1) + (n - ke) = n + 1; omega
  rw [hico_eq] at hinc_s
  have hlk_s := evalOutVecLo5To9DI_sound hP hke_le hpre hw_nn hw_sum hv_mem
    hs0_eq hs1_eq hm0_eq hm1_eq hvj_spec hvjm_spec hvjh_spec hm3_spec hm4_spec
    huue_m hu_eff_in.2 hlk_eq
  have hbk_lo_nn := hpre.bPmf_lo_nn hbk_get
  have hbk_lo_le := (hpre.bPmf_mem hbk_get).2.1
  set fRawHi := Grid16.zipWith3 (fun bv lk ic =>
    let negOutHi := (DInterval.mul (ptDI bkI.lo) (ptDI (SInt.negate lk))).hi
    SInt.add (SInt.add bv negOutHi) ic) bvec lkLo incHi
  have hout_neg_le :
      -bkI.lo.toReal * (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) ≤
        ∑ v : Fin 4 × Fin 4, w v *
          (DInterval.mul (ptDI bkI.lo) (ptDI (SInt.negate (lkLo.get v)))).hi.toReal := by
    have hsum_neg : -bkI.lo.toReal * (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) =
        ∑ v : Fin 4 × Fin 4, w v * (bkI.lo.toReal * (SInt.negate (lkLo.get v)).toReal) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [SInt.toReal_negate]; ring
    rw [hsum_neg]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    exact (DInterval.mem_mul (ptDI_mem_self _) (ptDI_mem_self _)).2
  have hfRaw_eq :
      (∑ v : Fin 4 × Fin 4, w v * (fRawHi.get v).toReal) =
        (∑ v : Fin 4 × Fin 4, w v * (bvec.get v).toReal) +
          (∑ v : Fin 4 × Fin 4, w v *
            (DInterval.mul (ptDI bkI.lo) (ptDI (SInt.negate (lkLo.get v)))).hi.toReal) +
          (∑ v : Fin 4 × Fin 4, w v * (incHi.get v).toReal) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [fRawHi]; rw [Grid16.get_zipWith3, SInt.toReal_add, SInt.toReal_add]; ring
  have hctrl :
      (∑ j ∈ Finset.range (ke + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
        bkI.lo.toReal * (∑ v : Fin 4 × Fin 4, w v * (lkLo.get v).toReal) +
        (∑ j ∈ Finset.Ico (ke + 1) (n + 1),
          signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
              {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u_eff - ((j : ℝ) - (ke : ℝ))}) -
        gaussianCDF (((ke : ℝ) + u_eff - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      ∑ v : Fin 4 × Fin 4, w v * (fRawHi.get v).toReal := by
    rw [hfRaw_eq]
    linarith [hb_s, hout_neg_le, hinc_s]
  -- 3. Unpack `checkVerticesLagrangian5To9DI` and apply `whole_cell_lagrangian_count_lt`:
  set useR4d := Nat.beq (readBits5To9 (readBits5To9 (readBits5To9 s 2).2 1).2 1).1 1
  set s4_out := readBits5To9 s4 5
  set s5_q0 := if Nat.ble 11 s4_out.1 && Nat.ble s4_out.1 16 && Nat.beq ke 2
    then readBits5To9 s4_out.2 12 else (0, s4_out.2)
  set lam1Q := (readBits5To9 s5_q0.2 20).1
  set lam2Q := (readBits5To9 (readBits5To9 s5_q0.2 20).2 20).1
  unfold checkVerticesLagrangian5To9DI at hlag_ok
  dsimp only at hlag_ok
  simp only [forceHighDI_eq, Bool.and_eq_true] at hlag_ok
  rcases hlag_ok with ⟨⟨_, _⟩, hall_ok⟩
  set lam1U : URat := ⟨lam1Q, 4096⟩
  set lam2U : URat := ⟨lam2Q, 4096⟩
  have hlam1_m : (DInterval.ofURat lam1U).mem lam1U.toReal := DInterval.mem_ofURat rfl
  have hlam2_m : (DInterval.ofURat lam2U).mem lam2U.toReal := DInterval.mem_ofURat rfl
  set lam₁ := lam1U.toReal
  set lam₂ : ℝ := if pre.useDef then lam2U.toReal else 0
  set H_def_v : Fin 4 × Fin 4 → ℝ := fun v => if pre.useDef then (pre.hDefLo.get v).toReal else 0
  set H_def_mu' : ℝ := if pre.useDef then H_def_mu else 0
  set rGrid := if useR4d then pre.rVertsLo else Grid16.const pre.rConstLo
  have hHdef_np' : H_def_mu' ≤ 0 := by
    dsimp [H_def_mu']; cases pre.useDef <;> simp [hHdef_np]
  have hHdef_conc' : (∑ v : Fin 4 × Fin 4, w v * H_def_v v) ≤ H_def_mu' := by
    dsimp [H_def_v, H_def_mu']
    cases hdef_b : pre.useDef
    · simp
    · simpa [hdef_b] using hHdef_le hdef_b
  have hlam2_nn : 0 ≤ lam₂ := by
    dsimp [lam₂]; cases pre.useDef <;> simp [URat.toReal_nonneg]
  have hr_rho : (∑ v : Fin 4 × Fin 4, w v * (rGrid.get v).toReal) ≤ thirdAbsoluteMoment P := by
    dsimp [rGrid]
    cases huse : useR4d
    · simp only [Bool.false_eq_true, ↓reduceIte, Grid16.get_const, ← Finset.sum_mul, hw_sum, one_mul]
      exact hpre.rConst_le
    · simpa [huse] using hrVerts_le
  have hv_all := (Grid16.all_eq_true_iff id _).mp hall_ok
  have hv_check : ∀ v : Fin 4 × Fin 4,
      0 < (rGrid.get v).toReal ∧
      pre.sqnI.hi.toReal *
        (max 0 ((fRawHi.get v).toReal - lam₁ * (pre.hRhoLo.get v).toReal - lam₂ * H_def_v v) /
          (rGrid.get v).toReal) < 4097 / 10000 := by
    intro v
    have hcv := hv_all v
    rw [Grid16.get_zipWith, Grid16.get_zipWith3] at hcv
    dsimp only [id] at hcv
    simp only [Bool.and_eq_true] at hcv
    rcases hcv with ⟨hr_pg, hscore_lt_b⟩
    have hr_pos : 0 < (rGrid.get v).toReal := (DInterval.posGuard_iff _).mp hr_pg
    refine ⟨hr_pos, ?_⟩
    set pen1Lo := (DInterval.mul (DInterval.ofURat lam1U) (ptDI (pre.hRhoLo.get v))).lo
    set pen2Lo : SInt := if pre.useDef then
      (DInterval.mul (DInterval.ofURat lam2U) (ptDI (pre.hDefLo.get v))).lo else SInt.zero
    set fLagHi := SInt.maxZero (SInt.sub (SInt.sub (fRawHi.get v) pen1Lo) pen2Lo)
    have hp1_le : pen1Lo.toReal ≤ lam₁ * (pre.hRhoLo.get v).toReal :=
      (DInterval.mem_mul hlam1_m (ptDI_mem_self _)).1
    have hp2_le : pen2Lo.toReal ≤ lam₂ * H_def_v v := by
      dsimp [pen2Lo, lam₂, H_def_v]
      cases hdef_b : pre.useDef
      · simp
      · simpa [hdef_b] using (DInterval.mem_mul hlam2_m (ptDI_mem_self _)).1
    have hfLag_ge : max 0 ((fRawHi.get v).toReal - lam₁ * (pre.hRhoLo.get v).toReal - lam₂ * H_def_v v) ≤
        fLagHi.toReal := by
      dsimp [fLagHi]
      rw [SInt.toReal_maxZero, SInt.toReal_sub, SInt.toReal_sub]
      exact max_le_max le_rfl (by linarith)
    have hdiv_le :
        max 0 ((fRawHi.get v).toReal - lam₁ * (pre.hRhoLo.get v).toReal - lam₂ * H_def_v v) /
          (rGrid.get v).toReal ≤
        (DInterval.divPos (ptDI fLagHi) (ptDI (rGrid.get v))).hi.toReal := by
      have h1 := div_le_div_of_nonneg_right hfLag_ge hr_pos.le
      exact h1.trans (DInterval.mem_divPos hr_pg (ptDI_mem_self fLagHi) (ptDI_mem_self _)).2
    have hsqn_nn : 0 ≤ pre.sqnI.hi.toReal := (Real.sqrt_nonneg _).trans hpre.sqn_m.2
    have hmul_le :
        pre.sqnI.hi.toReal *
          (max 0 ((fRawHi.get v).toReal - lam₁ * (pre.hRhoLo.get v).toReal - lam₂ * H_def_v v) /
            (rGrid.get v).toReal) ≤
        (DInterval.mul (ptDI pre.sqnI.hi) (DInterval.divPos (ptDI fLagHi) (ptDI (rGrid.get v)))).hi.toReal := by
      have h1 : pre.sqnI.hi.toReal *
          (max 0 ((fRawHi.get v).toReal - lam₁ * (pre.hRhoLo.get v).toReal - lam₂ * H_def_v v) /
            (rGrid.get v).toReal) ≤
          pre.sqnI.hi.toReal * (fLagHi.toReal / (rGrid.get v).toReal) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfLag_ge hr_pos.le) hsqn_nn
      exact h1.trans (DInterval.mem_mul (ptDI_mem_self pre.sqnI.hi)
        (DInterval.mem_divPos hr_pg (ptDI_mem_self fLagHi) (ptDI_mem_self (rGrid.get v)))).2
    have hscore_lt :
        (DInterval.mul (ptDI pre.sqnI.hi) (DInterval.divPos (ptDI fLagHi) (ptDI (rGrid.get v)))).hi.toReal <
          target4097Lo.toReal := by
      have hcv_lt := (SInt.blt_iff _ _).mp hscore_lt_b
      exact hcv_lt
    exact (hmul_le.trans_lt hscore_lt).trans_le target4097Lo_le
  exact whole_cell_lagrangian_count_lt hP hn_pos hke_le hke_u
    le_rfl hbk_lo_nn hbk_lo_le (fun _ _ => le_rfl) hlk_s (fun _ _ => le_rfl) le_rfl
    Finset.univ fintype_grid16_nonempty
    (fun v => (fRawHi.get v).toReal) (fun v => (pre.hRhoLo.get v).toReal) H_def_v
    (fun v => (rGrid.get v).toReal) w
    hctrl (fun v _ => hw_nn v) hw_sum le_rfl
    hHrho_np hHrho_le hHdef_np' hHdef_conc'
    lam1U.toReal_nonneg hlam2_nn rfl (fun v _ => (hv_check v).1) hr_rho hpre.sqn_m.2
    (fun v _ => (hv_check v).2)

private theorem verifyUStreamAux5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n k : Nat} (hk : k ≤ n) {a₀ a₁ H u : ℝ} {pre : CellCountPrecompDI}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    ∀ (uFuel : Nat) {u_l u_u : ℝ} {ulI uuI : DInterval} {s s' : Nat},
      u ∈ Icc u_l u_u → ulI.mem u_l → uuI.mem u_u →
      verifyUStreamAux5To9DI tTree node512 pre k uFuel ulI uuI s = some s' →
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [verifyUStreamAux5To9DI] at h
  | fuel' + 1, u_l, u_u, ulI, uuI, s, s', hu_in, hul_m, huu_m, h => by
    unfold verifyUStreamAux5To9DI verifyUStreamStep5To9DI at h
    by_cases htag : Nat.beq (readBits5To9 s 1).1 1 = true
    · simp only [htag, ↓reduceIte, forceHighDI_eq, forceHighNat_eq] at h
      obtain ⟨s2, hs1_eq, hs2_eq⟩ := Option.bind_eq_some_iff.mp h
      set u_m := (u_l + u_u) / 2
      have hum_m : (DInterval.divNat (DInterval.add ulI uuI) 2).mem u_m := by
        simpa [u_m] using DInterval.mem_divNat (DInterval.mem_add hul_m huu_m) (by decide : 0 < 2)
      rcases le_total u u_m with hleft | hright
      · exact verifyUStreamAux5To9DI_sound hP htab hk hpre hku fuel' ⟨hu_in.1, hleft⟩ hul_m hum_m hs1_eq
      · exact verifyUStreamAux5To9DI_sound hP htab hk hpre hku fuel' ⟨hright, hu_in.2⟩ hum_m huu_m hs2_eq
    · have htag_f := Bool.eq_false_iff.mpr htag
      simp only [htag_f, Bool.false_eq_true, ↓reduceIte, forceHighNat_eq] at h
      exact verifyULeaf5To9DI_sound hP htab hk hpre hku hu_in hul_m huu_m h

private theorem verifyAllKUStreamLoopDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n uFuel : Nat} {a₀ a₁ : ℝ} {pre : CellCountPrecompDI}
    {negHalf zeroI posHalf : DInterval}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (hnh_m : negHalf.mem (-(1 / 2 : ℝ))) (h0_m : zeroI.mem (0 : ℝ)) (hph_m : posHalf.mem (1 / 2 : ℝ)) :
    ∀ (rem k cur leftover : Nat),
      verifyAllKUStreamLoopDI tTree node512 pre uFuel negHalf zeroI posHalf rem k cur = some leftover →
      ∀ j, k ≤ j → j < k + rem → j ≤ n →
        ∀ (H u : ℝ), u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
          (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (j : ℝ) + u →
          Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
            (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000
  | 0, k, _, _, _, j, hkj, hjrem, _, _, _, _, _ => by omega
  | rem + 1, k, cur, leftover, h, j, hkj, hjrem, hjn, H, u, hu_in, hju => by
    unfold verifyAllKUStreamLoopDI at h
    obtain ⟨c1, hc1_eq, h1⟩ := Option.bind_eq_some_iff.mp h; clear h
    simp only [forceHighNat_eq] at h1
    obtain ⟨c2, hc2_eq, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
    rw [verifyUStreamFast5To9DI_eq] at hc1_eq hc2_eq
    rcases eq_or_lt_of_le hkj with rfl | hk_lt
    · rcases le_total u 0 with hu_neg | hu_pos
      · exact verifyUStreamAux5To9DI_sound hP htab hjn hpre hju uFuel ⟨hu_in.1, hu_neg⟩ hnh_m h0_m hc1_eq
      · exact verifyUStreamAux5To9DI_sound hP htab hjn hpre hju uFuel ⟨hu_pos, hu_in.2⟩ h0_m hph_m hc2_eq
    · exact verifyAllKUStreamLoopDI_sound hP htab hpre hnh_m h0_m hph_m rem (Nat.add k 1) c2 leftover h2
        j (by change k + 1 ≤ j; omega) (by change j < (k + 1) + rem; omega) hjn H u hu_in hju

theorem verifyAllKUStream5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n uFuel s : Nat} {a₀ a₁ : ℝ} {pre : CellCountPrecompDI}
    (hpre : ValidCellCountPrecomp5To9 P n a₀ a₁ pre)
    (h : verifyAllKUStream5To9DI tTree node512 pre uFuel s = true) (H : ℝ) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) < 4097 / 10000 := by
  unfold verifyAllKUStream5To9DI at h
  rw [hpre.hn_eq] at h
  simp only [forceHighDI_eq, Bool.and_eq_true] at h
  rcases h with ⟨⟨hray_neg_ok, hray_pos_ok⟩, hloop_ok⟩
  rcases threshold_rays_or_count_phase n ((n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H) with
    hz_neg | hz_pos | ⟨k, hk_le, u, hu_in, hku⟩
  · exact hpre.rayNeg_sound hray_neg_ok H hz_neg
  · exact hpre.rayPos_sound hray_pos_ok H hz_pos
  · cases hloop : verifyAllKUStreamLoopDI tTree node512 pre uFuel
        (DInterval.neg (DInterval.ofURat ⟨1, 2⟩)) DInterval.zero (DInterval.ofURat ⟨1, 2⟩)
        (Nat.add n 1) 0 s with
    | none => rw [hloop] at hloop_ok; cases hloop_ok
    | some leftover =>
      have hph_m : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      have h0_m : DInterval.zero.mem (0 : ℝ) := by
        unfold DInterval.zero DInterval.mem; simp
      exact verifyAllKUStreamLoopDI_sound hP htab hpre (DInterval.mem_neg hph_m) h0_m hph_m
        (Nat.add n 1) 0 s leftover hloop k (Nat.zero_le k) (by change k < 0 + (n + 1); omega)
        hk_le H u hu_in hku

/-! ## 6. Recursive `CellTree5To9` Soundness, Subtree Combiner, Panel Coverage, & Negative Controls -/

theorem checkCellTree5To9Aux_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512)
    {n uFuel : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) {H : ℝ}
    {rminOptU : Option URat} {rcapU : URat}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc : optimalConstant n ∈ Icc (4097 / 10000 : ℝ) (501 / 1000))
    (hsupp_step : StepSupportAtN P n)
    (hrcap_top : rcapU.toReal ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ))
    (hρ_le : thirdAbsoluteMoment P ≤ rcapU.toReal)
    (hrmin_ok : ∀ rmU : URat, rminOptU = some rmU → rmU.toReal < thirdAbsoluteMoment P)
    (hno_corner : n = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P)) :
    ∀ {box : CellBox5To9} {tree : CellTree5To9},
      (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc box.pl.toReal box.pu.toReal →
      (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc box.s0l.toReal box.s0u.toReal →
      (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc box.s1l.toReal box.s1u.toReal →
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel box tree = true →
      False
  | box, .split axis cutU left right, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hcut_v, hbr⟩
    by_cases ha0 : Nat.beq axis 0 = true
    · simp only [ha0, ↓reduceIte, Bool.and_eq_true] at hbr
      rcases hbr with ⟨⟨⟨_, _⟩, hleft⟩, hright⟩
      rcases le_total (P (Ioi (0 : ℝ)) : ℝ) cutU.toReal with hle | hge
      · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
          hrmin_ok hno_corner (box := { box with pu := cutU }) ⟨hp.1, hle⟩ hs₀ hs₁ hleft
      · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
          hrmin_ok hno_corner (box := { box with pl := cutU }) ⟨hge, hp.2⟩ hs₀ hs₁ hright
    · have ha0_f := Bool.eq_false_iff.mpr ha0
      simp only [ha0_f, Bool.false_eq_true, ↓reduceIte] at hbr
      by_cases ha1 : Nat.beq axis 1 = true
      · simp only [ha1, ↓reduceIte, Bool.and_eq_true] at hbr
        rcases hbr with ⟨⟨⟨_, _⟩, hleft⟩, hright⟩
        rcases le_total (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) cutU.toReal with hle | hge
        · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
            hrmin_ok hno_corner (box := { box with s0u := cutU }) hp ⟨hs₀.1, hle⟩ hs₁ hleft
        · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
            hrmin_ok hno_corner (box := { box with s0l := cutU }) hp ⟨hge, hs₀.2⟩ hs₁ hright
      · have ha1_f := Bool.eq_false_iff.mpr ha1
        simp only [ha1_f, Bool.false_eq_true, ↓reduceIte] at hbr
        by_cases ha2 : Nat.beq axis 2 = true
        · simp only [ha2, ↓reduceIte, Bool.and_eq_true] at hbr
          rcases hbr with ⟨⟨⟨_, _⟩, hleft⟩, hright⟩
          rcases le_total (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) cutU.toReal with hle | hge
          · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
              hrmin_ok hno_corner (box := { box with s1u := cutU }) hp hs₀ ⟨hs₁.1, hle⟩ hleft
          · exact checkCellTree5To9Aux_sound hP htab hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
              hrmin_ok hno_corner (box := { box with s1l := cutU }) hp hs₀ ⟨hge, hs₁.2⟩ hright
        · have ha2_f := Bool.eq_false_iff.mpr ha2
          simp [ha2_f] at hbr
  | box, .pruneTangent refines, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      cases htan : coupledTangentRhoExcessLo5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI (DInterval.ofURat st.a0MaxU) (DInterval.ofURat st.a1MaxU) st.rcapI with
      | none => rw [htan] at h; cases h
      | some ex =>
        rw [htan] at h; dsimp only at h
        obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
          hrcap_top hρ_le hp hs₀ hs₁ href
        have hex_le := coupledTangentRhoExcessLo5To9DI_sound hP htan hst.unit_pl hst.unit_pu
          hst.pl0 hst.pu1 hst.pl_pos hst.ql_pos hst.pl_m hst.pu_m hst.ql_m hst.qu_m
          hst.v_lo_pos.le hst.v_m hst.hp
          hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
          (DInterval.mem_ofURat hst.a0Max_v) (hst.b0.mono fun u hu => hu.trans hst.a0_in.2)
          (DInterval.mem_ofURat hst.a1Max_v) (hst.b1.mono fun u hu => (neg_le_neg hst.a1_in.2).trans hu)
          hst.rcap_m
        have hex_pos : 0 < ex.toReal := by
          have := (SInt.blt_iff _ _).mp h; rwa [SInt.toReal_zero] at this
        have hrhs_np : (thirdAbsoluteMoment P - rcapU.toReal) * (signScaleH P) ^ 3 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hst.ρ_le]) (pow_pos (signScaleH_pos hP) 3).le
        linarith
  | box, .pruneOutward refines, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
        hrcap_top hρ_le hp hs₀ hs₁ href
      exact pruneOutward_false hP hst h
  | box, .pruneRectEmpty refines rtree, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
        hrcap_top hρ_le hp hs₀ hs₁ href
      have hhu_m : st.huPt.mem st.huPt.hi.toReal := ⟨by rw [hst.hu_eq], le_rfl⟩
      obtain ⟨_, _, hout0, hout1⟩ := signNoise_outward_bounds_of_ae_abs_le hP hst.supp
      set o0uHi := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat st.rUrat)) st.plI).hi
      set o1uHi := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat st.rUrat)) st.qlI).hi
      have ho0_ae : ∀ᵐ u ∂Mixture.negativeSignNoise P, -max 0 o0uHi.toReal ≤ u := by
        have hge : max 0 (signScaleH P * st.rUrat.toReal - (P (Ioi (0 : ℝ)) : ℝ)) ≤ max 0 o0uHi.toReal := by
          refine max_le_max le_rfl ?_
          have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m (DInterval.mem_ofURat hst.r_v)) hst.pl_m).2
          have hhr := mul_le_mul_of_nonneg_right hst.h_in.2 st.rUrat.toReal_nonneg
          linarith [hst.hp.1, hhr, hm]
        exact hout0.mono fun u hu => (neg_le_neg hge).trans hu
      have ho1_ae : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ max 0 o1uHi.toReal := by
        have hge : max 0 (signScaleH P * st.rUrat.toReal - (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ max 0 o1uHi.toReal := by
          refine max_le_max le_rfl ?_
          have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m (DInterval.mem_ofURat hst.r_v)) hst.ql_m).2
          have hhr := mul_le_mul_of_nonneg_right hst.h_in.2 st.rUrat.toReal_nonneg
          linarith [hst.hp.2, hhr, hm]
        exact hout1.mono fun u hu => hu.trans hge
      have hempty := checkRect2dTree5To9DI_sound hP h hst.unit_pl hst.unit_pu
        hst.pl0 hst.pu1 hst.pl_pos hst.ql_pos hst.pl_m hst.pu_m hst.ql_m hst.qu_m
        hst.v_lo_pos.le hst.v_ord hst.v_m hst.hp
        hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
        hst.rcap_m hst.ρ_le ho0_ae ho1_ae hst.b0 hst.b1
        (fun hd => (hst.dcap_ok hd).2) hst.sc_def
        hst.a0Min_v hst.a0Max_v hst.a1Min_v hst.a1Max_v hst.a0_in hst.a1_in
      obtain ⟨_, _, _, _, _, ha0_bad, _, _⟩ := hempty
      have hbad := ha0_bad.1.trans ha0_bad.2
      norm_num [URat.toReal] at hbad
  | box, .pruneFarkas refines fkDual, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      cases hmh_eq : computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => rw [hmh_eq] at h; cases h
      | some mh =>
        rw [hmh_eq] at h; dsimp only at h
        obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
          hrcap_top hρ_le hp hs₀ hs₁ href
        have hmh := computeMuBoxAndHalfplanes5To9DI_sound hP hst hmh_eq
        exact checkRect2dFarkas5To9DI_sound h hmh.mu0_m hmh.mu1_m
          hmh.a1_hp_m hmh.b1_hp_m hmh.rhs1_ok hmh.a2_hp_m hmh.b2_hp_m hmh.rhs2_ok
  | box, .pruneRhoBounds refines lpRlo lpRhi rlCertU, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      cases hmh_eq : computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => rw [hmh_eq] at h; cases h
      | some mh =>
        rw [hmh_eq] at h; dsimp only at h
        cases hrho_eq : evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => rw [hrho_eq] at h; cases h
        | some r3 =>
          rcases r3 with ⟨rlLo, ruHi, ruCHi⟩
          rw [hrho_eq] at h; dsimp only at h
          obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
            hrcap_top hρ_le hp hs₀ hs₁ href
          have hmh := computeMuBoxAndHalfplanes5To9DI_sound hP hst hmh_eq
          obtain ⟨_, hrl_le, hru_ge, _, _⟩ := evalRhoBoundsFromDual5To9DI_sound hP hst hmh hrho_eq
          simp only [Bool.or_eq_true] at h
          rcases h with (hrcap_pr | hrmin_pr) | hcorner_pr
          · have hlt := (SInt.blt_iff _ _).mp hrcap_pr
            linarith [hst.ρ_le, hst.rcap_m.2, hlt, hrl_le]
          · cases hrm : rminOptU with
            | none => rw [hrm] at hrmin_pr; cases hrmin_pr
            | some rmU =>
              rw [hrm] at hrmin_pr; dsimp only at hrmin_pr
              simp only [Bool.and_eq_true] at hrmin_pr
              rcases hrmin_pr with ⟨hrm_v, hru_le_b⟩
              have hru_le := (SInt.ble_iff _ _).mp hru_le_b
              have hrm_m := (DInterval.mem_ofURat hrm_v).1
              have hrm_lt := hrmin_ok rmU hrm
              linarith [hru_ge, hru_le, hrm_m, hrm_lt]
          · simp only [Bool.and_eq_true] at hcorner_pr
            rcases hcorner_pr with ⟨hn5_eq_b, hbeta_ok⟩
            have hn_eq5 : n = 5 := Nat.beq_eq.mp hn5_eq_b
            cases hbeta : betaBounds5To9DI st.plI st.puI st.vI st.qlI st.quI
                st.s0lI st.s0uI st.s1lI st.s1uI with
            | none => rw [hbeta] at hbeta_ok; cases hbeta_ok
            | some bI =>
              rw [hbeta] at hbeta_ok; dsimp only at hbeta_ok
              simp only [Bool.and_eq_true] at hbeta_ok
              rcases hbeta_ok with ⟨hrl_477_b, hb_17_b⟩
              have hb_m := betaBounds5To9DI_sound hP hbeta hst.pl0 hst.pu1
                hst.pl_m hst.pu_m hst.ql_m hst.qu_m hst.v_m hst.hp
                hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
              have h477_m : (477 / 400 : ℝ) ≤ (DInterval.ofURat ⟨477, 400⟩).hi.toReal := by
                simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨477, 400⟩) (by decide)).2
              have h17_m : (17 / 50 : ℝ) ≤ (DInterval.ofURat ⟨17, 50⟩).hi.toReal := by
                simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨17, 50⟩) (by decide)).2
              exact hno_corner hn_eq5
                ⟨h477_m.trans (((SInt.ble_iff _ _).mp hrl_477_b).trans hrl_le),
                 h17_m.trans (((SInt.ble_iff _ _).mp hb_17_b).trans hb_m.1)⟩
  | box, .pruneVerts4D refines lpRlo lpRhi rlCertU, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      cases hmh_eq : computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => rw [hmh_eq] at h; cases h
      | some mh =>
        rw [hmh_eq] at h; dsimp only at h
        cases hrho_eq : evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => rw [hrho_eq] at h; cases h
        | some r3 =>
          rcases r3 with ⟨rlLo, ruHi, ruCHi⟩
          rw [hrho_eq] at h; dsimp only at h
          cases hpre_eq : buildCellCountPrecomp5To9DI tTree node512 n
              box.pl box.pu box.s0l box.s0u box.s1l box.s1u
              st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
              rlLo st.rUrat st.rcapI st.hasDcap st.dcapHi with
          | none => rw [hpre_eq] at h; cases h
          | some pre =>
            rw [hpre_eq] at h; dsimp only at h
            simp only [CellCountPrecompDI.force_eq] at h
            obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
              hrcap_top hρ_le hp hs₀ hs₁ href
            have hmh := computeMuBoxAndHalfplanes5To9DI_sound hP hst hmh_eq
            obtain ⟨_, hrl_le, _, _, _⟩ := evalRhoBoundsFromDual5To9DI_sound hP hst hmh hrho_eq
            have hpre := buildCellCountPrecomp5To9DI_sound hP htab hn5 hn9 hst hrl_le hpre_eq
            obtain ⟨w, _, _, _, _, H_rho_mu, H_def_mu, hw_nn, hw_sum, _,
              _, _, _, _, _, _, hHrho_np, hHrho_le, hHdef_np, hHdef_le, _⟩ := hpre.trap4D
            have hpos_sum_of_all : ∀ (g : Grid16 SInt),
                Grid16.all (fun x => SInt.blt SInt.zero x) g = true →
                0 < ∑ v : Fin 4 × Fin 4, w v * (g.get v).toReal := by
              intro g hall
              have hpt : ∀ v : Fin 4 × Fin 4, 0 < (g.get v).toReal := fun v => by
                have := (SInt.blt_iff _ _).mp ((Grid16.all_eq_true_iff _ g).mp hall v)
                rwa [SInt.toReal_zero] at this
              obtain ⟨c, hmin⟩ : ∃ c, 0 < c ∧ ∀ v : Fin 4 × Fin 4, c ≤ (g.get v).toReal := by
                refine ⟨Finset.univ.inf' fintype_grid16_nonempty (fun v => (g.get v).toReal), ?_, ?_⟩
                · rw [Finset.lt_inf'_iff]; exact fun v _ => hpt v
                · exact fun v => Finset.inf'_le _ (Finset.mem_univ v)
              have hge : c ≤ ∑ v : Fin 4 × Fin 4, w v * (g.get v).toReal := by
                have hc_eq : c = ∑ v : Fin 4 × Fin 4, w v * c := by rw [← Finset.sum_mul, hw_sum, one_mul]
                rw [hc_eq]
                exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmin.2 v) (hw_nn v)
              exact hmin.1.trans_le hge
            simp only [Bool.or_eq_true, Bool.and_eq_true] at h
            rcases h with hrho_all | ⟨hdcap_b, hdef_all⟩
            · linarith [hpos_sum_of_all pre.hRhoLo hrho_all, hHrho_le, hHrho_np]
            · have huse_eq : pre.useDef = true := by
                unfold buildCellCountPrecomp5To9DI at hpre_eq
                obtain ⟨_, h1⟩ := guard_cond_eq_some hpre_eq
                obtain ⟨_, h2⟩ := guard_cond_eq_some h1
                obtain ⟨_, h3⟩ := guard_cond_eq_some h2
                obtain ⟨_, _, h4⟩ := Option.bind_eq_some_iff.mp h3
                obtain ⟨_, _, h5⟩ := Option.bind_eq_some_iff.mp h4
                obtain ⟨_, h6⟩ := guard_cond_eq_some h5
                obtain ⟨_, h7⟩ := guard_cond_eq_some h6
                obtain ⟨_, _, h8⟩ := Option.bind_eq_some_iff.mp h7
                obtain ⟨⟨_, _⟩, _, h9⟩ := Option.bind_eq_some_iff.mp h8
                obtain ⟨⟨_, _⟩, _, h10⟩ := Option.bind_eq_some_iff.mp h9
                injection h10 with hp_eq
                rw [← hp_eq]; exact hdcap_b
              linarith [hpos_sum_of_all pre.hDefLo hdef_all, hHdef_le huse_eq, hHdef_np]
  | box, .pass refines lpRlo lpRhi rlCertU uStream, hp, hs₀, hs₁, h => by
    unfold checkCellTree5To9Aux at h
    cases href : verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => rw [href] at h; cases h
    | some st =>
      rw [href] at h; dsimp only at h
      cases hmh_eq : computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => rw [hmh_eq] at h; cases h
      | some mh =>
        rw [hmh_eq] at h; dsimp only at h
        cases hrho_eq : evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => rw [hrho_eq] at h; cases h
        | some r3 =>
          rcases r3 with ⟨rlLo, ruHi, ruCHi⟩
          rw [hrho_eq] at h; dsimp only at h
          cases hpre_eq : buildCellCountPrecomp5To9DI tTree node512 n
              box.pl box.pu box.s0l box.s0u box.s1l box.s1u
              st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
              rlLo st.rUrat st.rcapI st.hasDcap st.dcapHi with
          | none => rw [hpre_eq] at h; cases h
          | some pre =>
            rw [hpre_eq] at h; dsimp only at h
            simp only [CellCountPrecompDI.force_eq] at h
            obtain ⟨a₀, a₁, hst⟩ := verifyRefineSteps5To9DI_sound hP hn5 hn9 hmax hc hsupp_step
              hrcap_top hρ_le hp hs₀ hs₁ href
            have hmh := computeMuBoxAndHalfplanes5To9DI_sound hP hst hmh_eq
            obtain ⟨_, hrl_le, _, _, _⟩ := evalRhoBoundsFromDual5To9DI_sound hP hst hmh hrho_eq
            have hpre := buildCellCountPrecomp5To9DI_sound hP htab hn5 hn9 hst hrl_le hpre_eq
            have hlt := verifyAllKUStream5To9DI_sound hP htab hpre h H
            linarith [hmax, hc.1, hlt]

theorem checkCellTree5To9_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n uFuel : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) {H : ℝ}
    {rminOptU : Option URat} {rcapU : URat} {box : CellBox5To9} {tree : CellTree5To9}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc : optimalConstant n ∈ Icc (4097 / 10000 : ℝ) (501 / 1000))
    (hsupp_step : StepSupportAtN P n)
    (hrcap_top : rcapU.toReal ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ))
    (hρ_le : thirdAbsoluteMoment P ≤ rcapU.toReal)
    (hrmin_ok : ∀ rmU : URat, rminOptU = some rmU → rmU.toReal < thirdAbsoluteMoment P)
    (hno_corner : n = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc box.pl.toReal box.pu.toReal)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc box.s0l.toReal box.s0u.toReal)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc box.s1l.toReal box.s1u.toReal)
    (h : checkCellTree5To9 n rminOptU rcapU uFuel box tree = true) :
    False :=
  checkCellTree5To9Aux_sound hP validTransTable_512 hn5 hn9 hmax hc hsupp_step hrcap_top hρ_le
    hrmin_ok hno_corner hp hs₀ hs₁ h

private theorem checkPanelBoxesCover5To9_sound_aux :
    ∀ (boxes : List CellBox5To9) {pCur pEnd : URat} {p s₀ s₁ : ℝ},
      (boxes ≠ [] ∨ pCur.toReal < p) →
      p ∈ Icc pCur.toReal pEnd.toReal →
      s₀ ∈ Icc (0 : ℝ) (1 / 2) →
      s₁ ∈ Icc (0 : ℝ) (1 / 2) →
      checkPanelBoxesCover5To9 pCur pEnd boxes = true →
      ∃ b ∈ boxes,
        p ∈ Icc b.pl.toReal b.pu.toReal ∧
        s₀ ∈ Icc b.s0l.toReal b.s0u.toReal ∧
        s₁ ∈ Icc b.s1l.toReal b.s1u.toReal
  | [], pCur, pEnd, p, _, _, hne, hp, _, _, h => by
    unfold checkPanelBoxesCover5To9 at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hpCur_v, hpEnd_v⟩, hle⟩
    have hgt : pCur.toReal < p := hne.resolve_left (by simp)
    have hle_r := URat.toReal_le_of_leVal hpEnd_v hpCur_v hle
    linarith [hp.2, hgt, hle_r]
  | b :: rest, pCur, pEnd, p, s₀, s₁, _, hp, hs₀, hs₁, h => by
    unfold checkPanelBoxesCover5To9 at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbpl_v, hbpu_v⟩, hbs0l_v⟩, hbs0u_v⟩, hbs1l_v⟩, hbs1u_v⟩,
      hpCur_v⟩, hpl_cur⟩, _⟩, hs0l_0⟩, hs0u_h⟩, hs1l_0⟩, hs1u_h⟩, hrest⟩
    rcases le_or_gt p b.pu.toReal with hp_le | hp_gt
    · refine ⟨b, List.mem_cons_self, ⟨?_, hp_le⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (URat.toReal_le_of_leVal hbpl_v hpCur_v hpl_cur).trans hp.1
      · exact (URat.toReal_le_of_leVal hbs0l_v (by decide) hs0l_0).trans (by norm_num [URat.toReal]; exact hs₀.1)
      · exact hs₀.2.trans (by simpa [URat.toReal] using URat.toReal_le_of_leVal (by decide) hbs0u_v hs0u_h)
      · exact (URat.toReal_le_of_leVal hbs1l_v (by decide) hs1l_0).trans (by norm_num [URat.toReal]; exact hs₁.1)
      · exact hs₁.2.trans (by simpa [URat.toReal] using URat.toReal_le_of_leVal (by decide) hbs1u_v hs1u_h)
    · obtain ⟨b', hb'_mem, hb'_spec⟩ :=
        checkPanelBoxesCover5To9_sound_aux rest (Or.inr hp_gt) ⟨hp_gt.le, hp.2⟩ hs₀ hs₁ hrest
      exact ⟨b', List.mem_cons_of_mem b hb'_mem, hb'_spec⟩

/-- Contiguous panel-list coverage soundness on `[pStart, pEnd] × [0, 1/2] × [0, 1/2]`. -/
theorem checkPanelBoxesCover5To9_sound {pStart pEnd : URat} {boxes : List CellBox5To9}
    (hne : boxes ≠ []) {p s₀ s₁ : ℝ}
    (hp : p ∈ Icc pStart.toReal pEnd.toReal)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) (1 / 2))
    (hs₁ : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h : checkPanelBoxesCover5To9 pStart pEnd boxes = true) :
    ∃ b ∈ boxes,
      p ∈ Icc b.pl.toReal b.pu.toReal ∧
      s₀ ∈ Icc b.s0l.toReal b.s0u.toReal ∧
      s₁ ∈ Icc b.s1l.toReal b.s1u.toReal :=
  checkPanelBoxesCover5To9_sound_aux boxes (Or.inl hne) hp hs₀ hs₁ h

/-! ### Corrupted-Certificate Negative Controls -/

/-- Negative control 1: `checkPanelBoxesCover5To9` rejects a non-contiguous `p`-panel list with a gap. -/
theorem checkPanelBoxesCover5To9_rejects_gap :
    checkPanelBoxesCover5To9 ⟨1, 4⟩ ⟨3, 4⟩
      [⟨⟨1, 4⟩, ⟨2, 5⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩,
       ⟨⟨3, 5⟩, ⟨3, 4⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩] = false := rfl

/-- Negative control 2: `checkCellTree5To9` rejects a malformed zero-denominator root box. -/
theorem checkCellTree5To9_rejects_invalid_box :
    checkCellTree5To9 5 (some ⟨11, 10⟩) ⟨6, 5⟩ 12
      ⟨⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
      (.pruneTangent []) = false := rfl

/-- Negative control 3: `checkCellTree5To9` rejects a `.split` node whose cut lies outside `[pl, pu]`. -/
theorem checkCellTree5To9_rejects_corrupted_split :
    checkCellTree5To9 5 (some ⟨11, 10⟩) ⟨6, 5⟩ 12
      ⟨⟨1, 4⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
      (.split 0 ⟨3, 4⟩ (.pruneTangent []) (.pruneTangent [])) = false := rfl

/-- Negative control 4: `verifyULeaf5To9DI` rejects a corrupted `uStream` with invalid shift mode `3`. -/
theorem verifyULeaf5To9DI_rejects_corrupted_stream (pre : CellCountPrecompDI) (k : Nat)
    (ulI uuI : DInterval) :
    verifyULeaf5To9DI transNodesTree512 transNode512 pre k ulI uuI 3 = none := rfl

/-- Negative control 5: `checkPanelBoxesCover5To9` rejects a zero-denominator `s0u = ⟨1, 0⟩` endpoint
(which would pass raw `URat.leVal ⟨1, 2⟩ ⟨1, 0⟩` without the `s0u.valid` guard). -/
theorem checkPanelBoxesCover5To9_rejects_invalid_s0u :
    checkPanelBoxesCover5To9 ⟨1, 4⟩ ⟨1, 2⟩
      [⟨⟨1, 4⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩] = false := rfl

end BerryEsseen

end

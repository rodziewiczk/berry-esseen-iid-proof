module

public import BerryEsseen.Certificates.FiveToNineHighCerts
import all BerryEsseen.Certificates.FiveToNineHighCerts

/-!
# Real Soundness of `checkHighStripRow4` on `12 ≤ n ≤ 14`

Extends `checkHighStripRow4` soundness (`FiveToNineHighCerts`) to `12 ≤ spec.n ≤ 14` without
modifying `FiveToNineHighCerts.lean` (preserving downstream precompiled caches). All underlying
analytical and interval primitives (`computeStripParamsChecked_sound`, `computeBucketSqrtG_sound`,
`evalHighBinsSlice_implies_tree`, `evalHighBinsTree_sound`, `evalBinForSqrtG_sound`,
`single_bucket_high_sound`) already hold for every `2 ≤ spec.n`.
-/

@[expose] public section

namespace BerryEsseen

noncomputable section

open MeasureTheory ProbabilityTheory Set

private theorem checkHighRowTailAndCaps_unpack_12_to_14
    {spec : HighStripRowSpec}
    (hn : spec.n = 12 ∨ spec.n = 13 ∨ spec.n = 14)
    {sG0 sG1 sG2 sG3 : SInt}
    {midSum : SInt × SInt × SInt × SInt}
    (h : checkHighRowTailAndCaps spec sG0 sG1 sG2 sG3 midSum = true) :
    ∃ t0 t1 t2 t3,
      evalTailForSqrtG spec.n sG0 = some t0 ∧
      evalTailForSqrtG spec.n sG1 = some t1 ∧
      evalTailForSqrtG spec.n sG2 = some t2 ∧
      evalTailForSqrtG spec.n sG3 = some t3 ∧
      SInt.ble (SInt.add midSum.1 t0) (DInterval.ofURat spec.cap0).lo = true ∧
      SInt.ble (SInt.add midSum.2.1 t1) (DInterval.ofURat spec.cap1).lo = true ∧
      SInt.ble (SInt.add midSum.2.2.1 t2) (DInterval.ofURat spec.cap2).lo = true ∧
      SInt.ble (SInt.add midSum.2.2.2 t3) (DInterval.ofURat spec.cap3).lo = true := by
  rcases spec with ⟨n, rl, ru, R, cap0, cap1, cap2, cap3⟩
  dsimp only at hn ⊢
  rcases hn with rfl | rfl | rfl <;> {
    rcases ht0 : evalTailForSqrtG _ sG0 with _ | t0
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0] at h; cases h
    rcases ht1 : evalTailForSqrtG _ sG1 with _ | t1
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1] at h; cases h
    rcases ht2 : evalTailForSqrtG _ sG2 with _ | t2
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2] at h; cases h
    rcases ht3 : evalTailForSqrtG _ sG3 with _ | t3
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2, ht3] at h; cases h
    unfold checkHighRowTailAndCaps at h
    simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2, ht3, Bool.and_eq_true] at h
    exact ⟨t0, t1, t2, t3, rfl, rfl, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  }

private theorem checkHighStripRow4Aux_sound_12_to_14
    {ubs : List UnivBinDI} (hubs_len : ubs.length = 512)
    (hubs_get512 : ∀ k (hk : k < 512),
      evalUnivBin k = some (ubs[k]'(by rw [hubs_len]; exact hk)))
    {spec : HighStripRowSpec}
    (hn_range : 12 ≤ spec.n ∧ spec.n ≤ 14)
    (hchk : checkHighStripRow4Aux ubs spec = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc spec.rl.toReal spec.ru.toReal) :
    spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true ∧
      spec.cap0.valid = true ∧ spec.cap1.valid = true ∧
      spec.cap2.valid = true ∧ spec.cap3.valid = true ∧
      1 ≤ spec.rl.toReal ∧ spec.rl.toReal ≤ spec.ru.toReal ∧
      fourierHighIntegral P spec.n ≤ spec.cap0.toReal ∧
      (|thirdSignedMoment P| ≤ 31 / 50 → fourierHighIntegral P spec.n ≤ spec.cap1.toReal) ∧
      (|thirdSignedMoment P| ≤ 14 / 25 → fourierHighIntegral P spec.n ≤ spec.cap2.toReal) ∧
      (|thirdSignedMoment P| ≤ 9 / 20 → fourierHighIntegral P spec.n ≤ spec.cap3.toReal) := by
  have hubs_get : ∀ i, (hi : i < ubs.length) → evalUnivBin i = some (ubs[i]'hi) := by
    intro i hi
    exact hubs_get512 i (hubs_len ▸ hi)
  unfold checkHighStripRow4Aux at hchk
  simp (config := { zeta := false, proj := false }) only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn_ble, hru_le3⟩, hc0_v⟩, hc1_v⟩, hc2_v⟩, hc3_v⟩, hbody⟩
  have hn2 : 2 ≤ spec.n := Nat.le_of_ble_eq_true hn_ble
  rcases ha0_eq : DInterval.profileA0Checked with _ | a0I
  · rw [ha0_eq] at hbody; cases hbody
  rw [ha0_eq] at hbody
  rcases hsp_eq : computeStripParamsChecked spec.rl spec.ru spec.R with _ | sp
  · rw [hsp_eq] at hbody; cases hbody
  rw [hsp_eq] at hbody
  dsimp (config := { zeta := false, proj := false }) only at hbody
  replace hbody := (forceHighDI_eq a0I _).symm.trans hbody
  replace hbody := (forceHighStripParams_eq sp _).symm.trans hbody
  rcases hsG0_eq : computeBucketSqrtG sp.gModHi ⟨10, 1⟩ with _ | sG0
  · simp (config := { zeta := false, proj := false }) only [hsG0_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG0_eq] at hbody
  rcases hsG1_eq : computeBucketSqrtG sp.gModHi ⟨961, 2500⟩ with _ | sG1
  · simp (config := { zeta := false, proj := false }) only [hsG1_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG1_eq] at hbody
  rcases hsG2_eq : computeBucketSqrtG sp.gModHi ⟨196, 625⟩ with _ | sG2
  · simp (config := { zeta := false, proj := false }) only [hsG2_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG2_eq] at hbody
  rcases hsG3_eq : computeBucketSqrtG sp.gModHi ⟨81, 400⟩ with _ | sG3
  · simp (config := { zeta := false, proj := false }) only [hsG3_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG3_eq] at hbody
  generalize hfuel : (10 : Nat) = fuelBins at hbody
  clear hfuel
  rcases hslice_eq : evalHighBinsSlice (evalBinQuadWithUniv a0I sp spec.n sG0 sG1 sG2 sG3)
      fuelBins 512 ubs with _ | ⟨midSum, remUbs⟩
  · simp (config := { zeta := false, proj := false }) only [hslice_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hslice_eq] at hbody
  have hslice_prep :
      evalHighBinsSlice (evalBinQuadWithUniv a0I sp spec.n sG0 sG1 sG2 sG3)
        fuelBins ubs.length (ubs ++ []) = some (midSum, remUbs) := by
    rw [hubs_len, List.append_nil]
    exact hslice_eq
  have htree_eq :
      evalHighBinsTree (evalBinQuad a0I sp spec.n sG0 sG1 sG2 sG3)
        fuelBins 0 512 = some midSum := by
    have htr := (evalHighBinsSlice_implies_tree a0I sp spec.n sG0 sG1 sG2 sG3
      fuelBins 0 ubs [] (midSum, remUbs)
      (fun i hi => by rw [Nat.zero_add]; exact hubs_get i hi)
      hslice_prep).2
    rw [hubs_len] at htr
    exact htr
  have hn_cases : spec.n = 12 ∨ spec.n = 13 ∨ spec.n = 14 := by omega
  obtain ⟨t0, t1, t2, t3, ht0_eq, ht1_eq, ht2_eq, ht3_eq, hb0, hb1, hb2, hb3⟩ :=
    checkHighRowTailAndCaps_unpack_12_to_14 hn_cases hbody
  have ha0_mem := (DInterval.mem_profileA0Checked ha0_eq).1
  have hsp_s := computeStripParamsChecked_sound hsp_eq
  have hhdr : spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true := by
    unfold computeStripParamsChecked at hsp_eq
    obtain ⟨hg, _⟩ := guard_cond_eq_some hsp_eq
    simp only [Bool.and_eq_true] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, URat.valid_of_pos hg.1.1.2⟩
  have hgMod0 := hsp_s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgMod_le := hsp_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hG0_nn, hsG0_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG0_eq
  obtain ⟨hG1_nn, hsG1_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG1_eq
  obtain ⟨hG2_nn, hsG2_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG2_eq
  obtain ⟨hG3_nn, hsG3_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG3_eq
  have hbin_unpack : ∀ k q,
      evalBinQuad a0I sp spec.n sG0 sG1 sG2 sG3 k = some q →
      ∃ sh, evalBinShared a0I sp spec.n k = some sh ∧
        evalBinForSqrtG spec.n sh sG0 = some q.1 ∧
        evalBinForSqrtG spec.n sh sG1 = some q.2.1 ∧
        evalBinForSqrtG spec.n sh sG2 = some q.2.2.1 ∧
        evalBinForSqrtG spec.n sh sG3 = some q.2.2.2 := by
    intro k q hq
    unfold evalBinQuad at hq
    obtain ⟨sh, hsh, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c0, hc0, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c1, hc1, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c2, hc2, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c3, hc3, hq⟩ := Option.bind_eq_some_iff.mp hq
    injection hq with hq_eq
    subst hq_eq
    exact ⟨sh, hsh, hc0, hc1, hc2, hc3⟩
  obtain ⟨caps0, hcaps0, hmid0⟩ := evalHighBinsTree_sound (proj := fun q => q.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, hc0, _, _, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG0_nn hsG0_s hc0)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps1, hcaps1, hmid1⟩ := evalHighBinsTree_sound (proj := fun q => q.2.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, hc1, _, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG1_nn hsG1_s hc1)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps2, hcaps2, hmid2⟩ := evalHighBinsTree_sound (proj := fun q => q.2.2.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, _, hc2, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG2_nn hsG2_s hc2)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps3, hcaps3, hmid3⟩ := evalHighBinsTree_sound (proj := fun q => q.2.2.2)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, _, _, hc3⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG3_nn hsG3_s hc3)
    fuelBins 0 512 midSum htree_eq
  refine ⟨hhdr.1, hhdr.2.1, hhdr.2.2, hc0_v, hc1_v, hc2_v, hc3_v, hsp_s.1, hsp_s.2.1,
    ?_, ?_, ?_, ?_⟩
  · have hru3 : spec.ru.toReal ≤ 3 := by
      simpa [URat.toReal] using URat.toReal_le_of_leVal hhdr.2.1 (by decide) hru_le3
    have hγ3 : |thirdSignedMoment P| ≤ 3 :=
      (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans (hρ.2.trans hru3)
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨10, 1⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ3 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc0_v ha0_mem hsp_eq
      hG0_nn hsG0_s hcaps0 hmid0 ht0_eq hb0
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨961, 2500⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc1_v ha0_mem hsp_eq
      hG1_nn hsG1_s hcaps1 hmid1 ht1_eq hb1
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨196, 625⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc2_v ha0_mem hsp_eq
      hG2_nn hsG2_s hcaps2 hmid2 ht2_eq hb2
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨81, 400⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc3_v ha0_mem hsp_eq
      hG3_nn hsG3_s hcaps3 hmid3 ht3_eq hb3

/-- Soundness of `checkHighStripRow4` on `12 ≤ spec.n ≤ 14`: certifies all 4 `|γ|`-bucket caps on
`fourierHighIntegral P spec.n` simultaneously for any `StandardizedLaw P` supported in `[-R, R]`
with `thirdAbsoluteMoment P ∈ [rl, ru]`. -/
theorem checkHighStripRow4_sound_12_to_14 {spec : HighStripRowSpec}
    (hn1214 : 12 ≤ spec.n ∧ spec.n ≤ 14)
    (hchk : checkHighStripRow4 spec = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc spec.rl.toReal spec.ru.toReal) :
    spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true ∧
      spec.cap0.valid = true ∧ spec.cap1.valid = true ∧
      spec.cap2.valid = true ∧ spec.cap3.valid = true ∧
      1 ≤ spec.rl.toReal ∧ spec.rl.toReal ≤ spec.ru.toReal ∧
      fourierHighIntegral P spec.n ≤ spec.cap0.toReal ∧
      (|thirdSignedMoment P| ≤ 31 / 50 → fourierHighIntegral P spec.n ≤ spec.cap1.toReal) ∧
      (|thirdSignedMoment P| ≤ 14 / 25 → fourierHighIntegral P spec.n ≤ spec.cap2.toReal) ∧
      (|thirdSignedMoment P| ≤ 9 / 20 → fourierHighIntegral P spec.n ≤ spec.cap3.toReal) :=
  checkHighStripRow4Aux_sound_12_to_14 univHighBins512_length univHighBins512_getElem
    hn1214 hchk hP hsupp hρ

end

end BerryEsseen

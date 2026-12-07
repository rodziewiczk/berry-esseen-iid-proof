module

public import BerryEsseen.Certificates.FiniteCountCerts
public import BerryEsseen.Certificates.FiniteCountFast

/-!
# Soundness Bridge for `FiniteCountFast.checkFiniteCountForestFast` and `checkSlimCountForestFast`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen.FiniteCountFast

/-- Strict `< esseenConstant` soundness theorem for `checkFiniteCountForestFast`. -/
theorem checkFiniteCountForestFast_lt_esseenConstant {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List FiniteCountTree}
    (hcap_lt : URat.leVal spec.scoreCap ⟨409732183701, 1000000000000⟩ = true)
    (hforest : checkFiniteCountForestFast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) < esseenConstant := by
  rw [checkFiniteCountForestFast_eq] at hforest
  exact checkFiniteCountForest_lt_esseenConstant hyp hcap_lt hforest

private theorem ownMgfUpperListNDIF_eq (ownZs : List Nat) (n k : Nat)
    (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    ownMgfUpperListNDIF ownZs n k hiI qLo plLo o0 a1 alI ahI uhI =
      ownMgfUpperListNDI ownZs n k hiI qLo plLo o0 a1 alI ahI uhI := by
  unfold ownMgfUpperListNDIF ownMgfUpperListNDI
  simp only [ownMgfUpperNLoopDIF_eq]

private theorem incomingLoopSelNDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (selProds : Nat → List IncMgfProd) (rem : Nat) :
    ∀ j : Nat,
      incomingLoopSelNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (fun idx => (selProds idx).map (mkPrepMgfProd n alI ahI)) rem j =
        incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selProds rem j := by
  induction rem with
  | zero => intro _; rfl
  | succ rem' ih =>
    intro j
    unfold incomingLoopSelNDIF incomingLoopSelNDI
    simp only [forceCountSInt_eq, forceCountDI_eq, forceCountNat_eq, id_eq,
      forceOptSInt_eq, sqrtCheckedF_eq, evalIncMgfNCandsF_eq hexp, ih, getMassBoundsCached_eq hpc]
    convert rfl

private theorem incomingPerCountSlimNDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (incZs : List Nat) (mgfHorizon : Nat) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountSlimNDIF incZs mgfHorizon phi0DI expTbl pCache n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountSlimNDI incZs mgfHorizon n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountSlimNDIF incomingPerCountSlimNDI
  rw [forceCountDI_eq]
  dsimp only
  cases ({ lo := nVl.lo, hi := nVh.hi } : DInterval).posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [buildIncProductsNDIF_eq]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI incZs with
    | none => rfl
    | some prods =>
      dsimp only
      rw [prepMgfProdsCPS_eq]
      have hmap :
          (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods.map (mkPrepMgfProd n alI ahI) else []) =
            (fun j => (if Nat.ble (Nat.sub j k) mgfHorizon then prods else []).map (mkPrepMgfProd n alI ahI)) := by
        funext j; split_ifs <;> rfl
      rw [hmap, incomingLoopSelNDIF_eq hexp hpc]
      cases incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I
          ⟨nVl.lo, nVh.hi⟩ (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods else [])
          (Nat.sub n k) (Nat.add k 1) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨incR, incL, incLip⟩
        simp only [forceCountSInt_eq, forceCountDI_eq, sqrtCheckedF_eq, expNegNonnegCheckedF_eq]
        convert rfl

private theorem checkSlimLeafStage4DIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) :
    checkSlimLeafStage4DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS =
      checkSlimLeafStage4DI ownZs incZs mgfHorizon useCent spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS := by
  unfold checkSlimLeafStage4DIF checkSlimLeafStage4DI
  simp only [forceCountDI_eq, forceCountSInt_eq, forceOptSInt_eq,
    getMassBoundsCached_eq hpc, getCumHiCached_eq hpc,
    ownMgfUpperListNDIF_eq, incomingPerCountSlimNDIF_eq hexp hpc, normalLowerAnyDIF_eq,
    centeredBinomGaussNDIF_eq hpc, checkFiniteLeafStage4ModeDIF_eq]
  convert rfl

private theorem checkSlimLeafStage3DIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) :
    checkSlimLeafStage3DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS =
      checkSlimLeafStage3DI ownZs incZs mgfHorizon useCent spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS := by
  unfold checkSlimLeafStage3DIF checkSlimLeafStage3DI
  simp only [forceCountSInt_eq, forceCountDI_eq, forceOptDICPS_eq, sqrtCheckedF_eq, fastPowDI_eq,
    sharpGatesPosDIF_eq, sharpLowerPrepDIF_eq, applyMonoSharpCutsDIF_eq, applySharpCutsDIF_eq,
    boxSharpLowerPrepDIF_eq, boundedCubicLoDIF_eq, cubicUpperHiDIF_eq,
    checkSlimLeafStage4DIF_eq hexp hpc]
  convert rfl

private theorem checkSlimLeafDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    checkSlimLeafDIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec.valid spec k b cert =
      checkSlimLeafDI ownZs incZs mgfHorizon useCent spec k b cert := by
  unfold checkSlimLeafDIF checkSlimLeafDI
  simp only [forceCountDI_eq, forceCountSInt_eq, stage1ContractDIF_eq, sqrtCheckedF_eq,
    forceOptSInt_eq, checkSlimLeafStage3DIF_eq hexp hpc]
  convert rfl

private theorem checkSlimTreeAuxF_sound {spec : FiniteCountSpec}
    (hsv : spec.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {expTbl : List (Option DInterval)} (hexp : ExpNegTblValid expTbl) :
    ∀ (tree : SlimCountTree) {curBox : Box5Shift} {pCache : ProbSlabCache},
      pCache.Valid →
      curBox.commonValid →
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) →
      checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache true spec k curBox tree = true →
      Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal
  | .leaf sc, curBox, pCache, hpc, _, hmem, htree => by
    unfold checkSlimTreeAuxF at htree
    rw [forceCountBool_eq, id_eq, ← hsv, checkSlimLeafDIF_eq hexp hpc, hsv] at htree
    exact checkSlimLeafDI_sound hyp hα0 hα1 hku hmem htree
  | .split axis left right, curBox, pCache, hpc, hcv, hmem, htree => by
    unfold checkSlimTreeAuxF at htree
    rw [splitBox5ShiftMidF_eq] at htree
    cases hsp : splitBox5ShiftMid curBox axis with
    | none => rw [hsp] at htree; simp at htree
    | some pair =>
      rcases pair with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      obtain ⟨hcvL, hcvR, hor⟩ := splitBox5ShiftMid_sound hcv hmem hsp
      cases hax : Nat.beq axis 0 with
      | false =>
        rw [hax] at htree
        simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq] at htree
        cases hokL : checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl pCache true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTreeAuxF_sound hsv hyp hα0 hα1 hku hexp left hpc hcvL hmemL hokL
          · exact checkSlimTreeAuxF_sound hsv hyp hα0 hα1 hku hexp right hpc hcvR hmemR htree
      | true =>
        rw [hax] at htree
        simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq] at htree
        cases hokL : checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl (buildProbSlabCache spec.n lBox.pL lBox.pU)
            true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTreeAuxF_sound hsv hyp hα0 hα1 hku hexp left
              (buildProbSlabCache_valid _ _ _) hcvL hmemL hokL
          · exact checkSlimTreeAuxF_sound hsv hyp hα0 hα1 hku hexp right
              (buildProbSlabCache_valid _ _ _) hcvR hmemR htree

private theorem checkSlimRootsAuxF_sound (spec : FiniteCountSpec) (rootBox : Box5Shift)
    (expTbl : List (Option DInterval)) (rootCache : ProbSlabCache) :
    ∀ (idx : Nat) (roots : List SlimCountTree) (k : Nat),
      idx ≤ k → k ≤ spec.n →
      checkSlimRootsAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl rootCache true spec rootBox idx roots = true →
      ∃ t : SlimCountTree,
        checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
          expTbl rootCache true spec k rootBox t = true
  | idx, [], k, hge, hle, haux => by
    unfold checkSlimRootsAuxF at haux
    have heq := Nat.eq_of_beq_eq_true haux
    change idx = spec.n + 1 at heq
    omega
  | idx, t :: ts, k, hge, hle, haux => by
    unfold checkSlimRootsAuxF at haux
    have hble : Nat.ble idx spec.n = true := Nat.ble_eq_true_of_le (hge.trans hle)
    rw [hble] at haux
    simp only [↓reduceIte, forceCountBool_eq, forceCountNat_eq] at haux
    cases hok : checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
        quarticKDI sigma10DI expTbl rootCache true spec idx rootBox t with
    | false => rw [hok] at haux; simp at haux
    | true =>
      rw [hok] at haux; simp only [↓reduceIte] at haux
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨t, hok⟩
      · exact checkSlimRootsAuxF_sound spec rootBox expTbl rootCache (idx + 1) ts k hlt hle haux

/-- End-to-end `≤ spec.scoreCap.toReal` soundness theorem for `checkSlimCountForestFast`. -/
theorem checkSlimCountForestFast_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTree}
    (hforest : checkSlimCountForestFast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkSlimCountForestFast at hforest
  simp only [forceCountBool_eq, forceOptDICPS_eq, sqrtCheckedF_eq, forceProbSlabCacheCPS_eq,
    globalPhi0F_eq, globalQuarticKF_eq, globalSigma10F_eq] at hforest
  cases hsv : spec.valid with
  | false => rw [hsv] at hforest; simp at hforest
  | true =>
    rw [hsv] at hforest
    simp only [Bool.true_and, Bool.and_eq_true] at hforest
    rcases hforest with ⟨_, hroots⟩
    obtain ⟨hroot_cv, k, α, u, hk_le_n, hα0, hα1, hku, hroot_mem⟩ :=
      finite_rootBox_witness hsv hyp
    obtain ⟨t, ht_ok⟩ := checkSlimRootsAuxF_sound spec spec.rootBoxShift globalExpNegTbl
      (buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU) 0 roots k
      (Nat.zero_le k) hk_le_n hroots
    exact checkSlimTreeAuxF_sound hsv hyp hα0 hα1 hku globalExpNegTbl_valid t
      (buildProbSlabCache_valid _ _ _) hroot_cv hroot_mem ht_ok

/-- Strict `< esseenConstant` soundness theorem for `checkSlimCountForestFast`. -/
theorem checkSlimCountForestFast_lt_esseenConstant {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTree}
    (hcap_lt : URat.leVal spec.scoreCap ⟨409732183701, 1000000000000⟩ = true)
    (hforest : checkSlimCountForestFast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) < esseenConstant := by
  have hle := checkSlimCountForestFast_sound hyp hforest
  have hspec_v : spec.valid = true := by
    unfold checkSlimCountForestFast at hforest
    simp only [forceCountBool_eq] at hforest
    cases hsv : spec.valid
    · rw [hsv] at hforest; simp at hforest
    · rfl
  obtain ⟨_, _, hcap_v, _⟩ := finite_spec_valid_props hspec_v
  have hcap_le : spec.scoreCap.toReal ≤ (409732183701 / 1000000000000 : ℝ) :=
    (URat.toReal_le_of_leVal hcap_v rfl hcap_lt).trans_eq (by unfold URat.toReal; norm_num)
  exact (hle.trans hcap_le).trans_lt esseenConstant_gt_409732183701_div_1000000000000

end BerryEsseen.FiniteCountFast

end

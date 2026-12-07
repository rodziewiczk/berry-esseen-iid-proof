module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.Support
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitB0
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBN
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.PanelsB0
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.PanelsBN
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P37
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P38
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P39
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P40
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P41
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P42
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P43
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P44
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P45
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P46
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P47
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P48
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P49
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P50
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P51
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobB0P52
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP34
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP35
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP36
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP37
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP38
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP39
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP40
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP41
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP42
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP43
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP44
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP45
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP46
public import BerryEsseen.Certificates.Data.Finite12To14.N12.JobBNP49

@[expose] public section
noncomputable section

open MeasureTheory
namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteAcq BerryEsseen.Data.Finite12To14.Floor12

private theorem all_and_split {α : Type*} (p1 p2 : α → Bool) :
    ∀ (l : List α), l.all (fun x => p1 x && p2 x) = true → (l.all p1 = true ∧ l.all p2 = true)
  | [], _ => ⟨rfl, rfl⟩
  | _ :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h1, h2⟩, hxs⟩ := h
    obtain ⟨ih1, ih2⟩ := all_and_split p1 p2 xs hxs
    exact ⟨⟨h1, ih1⟩, ⟨h2, ih2⟩⟩

private theorem all_cons_true {α : Type*} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_self]

private theorem mk_sharp_discharged {tbl cRay S e q hcCapOpt ch extraExports n pStart pEnd e0 rest verifiedSpecs}
    (hgrid : (decide (e0.pl ≤ pStart ∧ pStart ≤ pEnd) && panelEntriesCoverAux15To19 e0.pu pEnd rest) = true)
    (hall : (e0 :: rest).all (fun en =>
      checkPanelEntry15To19 tbl cRay S e q hcCapOpt ch.N (uratToRat ch.K) (uratToRat ch.cap)
        (uratToRat ch.rNeg) (uratToRat ch.rPos) ch.panelExports extraExports en &&
      checkSharpPanelEntryDischarged15To19 tbl cRay S e q hcCapOpt ch extraExports n verifiedSpecs en) = true) :
    checkSharpPanelCoverDischarged15To19 tbl cRay S e q hcCapOpt ch extraExports n pStart pEnd (e0 :: rest) verifiedSpecs = true := by
  obtain ⟨h1, h2⟩ := all_and_split _ _ (e0 :: rest) hall
  unfold checkSharpPanelCoverDischarged15To19 checkPanelCover15To19
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨hgrid, h1⟩, h2⟩

def specsB0 : List FiniteCountSpec :=
  [spec_b0_p37, spec_b0_p38, spec_b0_p39, spec_b0_p40, spec_b0_p41, spec_b0_p42, spec_b0_p43, spec_b0_p44, spec_b0_p45, spec_b0_p46, spec_b0_p47, spec_b0_p48, spec_b0_p49, spec_b0_p50, spec_b0_p51, spec_b0_p52]

theorem specsB0_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ} :
    ∀ sp ∈ specsB0, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant := by
  intro sp hmem hhyp
  simp only [specsB0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b0_p37_lt_esseen hhyp
  · exact b0_p38_lt_esseen hhyp
  · exact b0_p39_lt_esseen hhyp
  · exact b0_p40_lt_esseen hhyp
  · exact b0_p41_lt_esseen hhyp
  · exact b0_p42_lt_esseen hhyp
  · exact b0_p43_lt_esseen hhyp
  · exact b0_p44_lt_esseen hhyp
  · exact b0_p45_lt_esseen hhyp
  · exact b0_p46_lt_esseen hhyp
  · exact b0_p47_lt_esseen hhyp
  · exact b0_p48_lt_esseen hhyp
  · exact b0_p49_lt_esseen hhyp
  · exact b0_p50_lt_esseen hhyp
  · exact b0_p51_lt_esseen hhyp
  · exact b0_p52_lt_esseen hhyp

private def dischargedB0_ok_pred (en : PanelEntry15To19) : Bool :=
  checkPanelEntry15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨69, 200⟩) initChainB0.N
    (uratToRat initChainB0.K) (uratToRat initChainB0.cap)
    (uratToRat initChainB0.rNeg) (uratToRat initChainB0.rPos) initChainB0.panelExports extraExports_B0 en &&
  checkSharpPanelEntryDischarged15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨69, 200⟩) initChainB0 extraExports_B0 12 specsB0 en

private theorem dischargedB0_ok_grid :
    (decide (entriesB0_0.pl ≤ (37 / 100 : ℚ) ∧ (37 / 100 : ℚ) ≤ (63 / 100 : ℚ)) &&
      panelEntriesCoverAux15To19 entriesB0_0.pu (63 / 100 : ℚ)
        [entriesB0_1, entriesB0_2, entriesB0_3, entriesB0_4, entriesB0_5, entriesB0_6, entriesB0_7, entriesB0_8, entriesB0_9, entriesB0_10, entriesB0_11, entriesB0_12, entriesB0_13, entriesB0_14, entriesB0_15, entriesB0_16, entriesB0_17, entriesB0_18, entriesB0_19, entriesB0_20, entriesB0_21, entriesB0_22, entriesB0_23, entriesB0_24, entriesB0_25]) = true := by
  prawitz_kernel_rfl

private theorem dischargedB0_ok_p0 : dischargedB0_ok_pred entriesB0_0 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p1 : dischargedB0_ok_pred entriesB0_1 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p2 : dischargedB0_ok_pred entriesB0_2 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p3 : dischargedB0_ok_pred entriesB0_3 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p4 : dischargedB0_ok_pred entriesB0_4 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p5 : dischargedB0_ok_pred entriesB0_5 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p6 : dischargedB0_ok_pred entriesB0_6 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p7 : dischargedB0_ok_pred entriesB0_7 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p8 : dischargedB0_ok_pred entriesB0_8 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p9 : dischargedB0_ok_pred entriesB0_9 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p10 : dischargedB0_ok_pred entriesB0_10 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p11 : dischargedB0_ok_pred entriesB0_11 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p12 : dischargedB0_ok_pred entriesB0_12 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p13 : dischargedB0_ok_pred entriesB0_13 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p14 : dischargedB0_ok_pred entriesB0_14 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p15 : dischargedB0_ok_pred entriesB0_15 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p16 : dischargedB0_ok_pred entriesB0_16 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p17 : dischargedB0_ok_pred entriesB0_17 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p18 : dischargedB0_ok_pred entriesB0_18 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p19 : dischargedB0_ok_pred entriesB0_19 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p20 : dischargedB0_ok_pred entriesB0_20 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p21 : dischargedB0_ok_pred entriesB0_21 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p22 : dischargedB0_ok_pred entriesB0_22 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p23 : dischargedB0_ok_pred entriesB0_23 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p24 : dischargedB0_ok_pred entriesB0_24 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_p25 : dischargedB0_ok_pred entriesB0_25 = true := by prawitz_kernel_rfl
private theorem dischargedB0_ok_nil : ([] : List PanelEntry15To19).all dischargedB0_ok_pred = true := rfl

theorem dischargedB0_ok :
    checkSharpPanelCoverDischarged15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨69, 200⟩)
      initChainB0 extraExports_B0 12 (37 / 100) (63 / 100) entriesB0 specsB0 = true :=
  mk_sharp_discharged dischargedB0_ok_grid (all_cons_true dischargedB0_ok_p0 (all_cons_true dischargedB0_ok_p1 (all_cons_true dischargedB0_ok_p2 (all_cons_true dischargedB0_ok_p3 (all_cons_true dischargedB0_ok_p4 (all_cons_true dischargedB0_ok_p5 (all_cons_true dischargedB0_ok_p6 (all_cons_true dischargedB0_ok_p7 (all_cons_true dischargedB0_ok_p8 (all_cons_true dischargedB0_ok_p9 (all_cons_true dischargedB0_ok_p10 (all_cons_true dischargedB0_ok_p11 (all_cons_true dischargedB0_ok_p12 (all_cons_true dischargedB0_ok_p13 (all_cons_true dischargedB0_ok_p14 (all_cons_true dischargedB0_ok_p15 (all_cons_true dischargedB0_ok_p16 (all_cons_true dischargedB0_ok_p17 (all_cons_true dischargedB0_ok_p18 (all_cons_true dischargedB0_ok_p19 (all_cons_true dischargedB0_ok_p20 (all_cons_true dischargedB0_ok_p21 (all_cons_true dischargedB0_ok_p22 (all_cons_true dischargedB0_ok_p23 (all_cons_true dischargedB0_ok_p24 (all_cons_true dischargedB0_ok_p25 dischargedB0_ok_nil))))))))))))))))))))))))))

def specsBN : List FiniteCountSpec :=
  [spec_bn_p34, spec_bn_p35, spec_bn_p36, spec_bn_p37, spec_bn_p38, spec_bn_p39, spec_bn_p40, spec_bn_p41, spec_bn_p42, spec_bn_p43, spec_bn_p44, spec_bn_p45, spec_bn_p46, spec_bn_p49]

theorem specsBN_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ} :
    ∀ sp ∈ specsBN, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant := by
  intro sp hmem hhyp
  simp only [specsBN, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bn_p34_lt_esseen hhyp
  · exact bn_p35_lt_esseen hhyp
  · exact bn_p36_lt_esseen hhyp
  · exact bn_p37_lt_esseen hhyp
  · exact bn_p38_lt_esseen hhyp
  · exact bn_p39_lt_esseen hhyp
  · exact bn_p40_lt_esseen hhyp
  · exact bn_p41_lt_esseen hhyp
  · exact bn_p42_lt_esseen hhyp
  · exact bn_p43_lt_esseen hhyp
  · exact bn_p44_lt_esseen hhyp
  · exact bn_p45_lt_esseen hhyp
  · exact bn_p46_lt_esseen hhyp
  · exact bn_p49_lt_esseen hhyp

theorem dischargedBN_p47_to_48_gap_ok :
    checkSharpPanelCoverDischarged15To19 suppTbl ⟨819, 2000⟩
      ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨93, 250⟩)
      initChainBN extraExports_BN 12 (47 / 100) (49 / 100)
      [entriesBN_13, entriesBN_14] [] = true := by
  prawitz_kernel_rfl

private def dischargedBN_ok_pred (en : PanelEntry15To19) : Bool :=
  checkPanelEntry15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨93, 250⟩) initChainBN.N
    (uratToRat initChainBN.K) (uratToRat initChainBN.cap)
    (uratToRat initChainBN.rNeg) (uratToRat initChainBN.rPos) initChainBN.panelExports extraExports_BN en &&
  checkSharpPanelEntryDischarged15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨93, 250⟩) initChainBN extraExports_BN 12 specsBN en

private theorem dischargedBN_ok_grid :
    (decide (entriesBN_0.pl ≤ (34 / 100 : ℚ) ∧ (34 / 100 : ℚ) ≤ (66 / 100 : ℚ)) &&
      panelEntriesCoverAux15To19 entriesBN_0.pu (66 / 100 : ℚ)
        [entriesBN_1, entriesBN_2, entriesBN_3, entriesBN_4, entriesBN_5, entriesBN_6, entriesBN_7, entriesBN_8, entriesBN_9, entriesBN_10, entriesBN_11, entriesBN_12, entriesBN_13, entriesBN_14, entriesBN_15, entriesBN_16, entriesBN_17, entriesBN_18, entriesBN_19, entriesBN_20, entriesBN_21, entriesBN_22, entriesBN_23, entriesBN_24, entriesBN_25, entriesBN_26, entriesBN_27, entriesBN_28, entriesBN_29, entriesBN_30, entriesBN_31]) = true := by
  prawitz_kernel_rfl

private theorem dischargedBN_ok_p0 : dischargedBN_ok_pred entriesBN_0 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p1 : dischargedBN_ok_pred entriesBN_1 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p2 : dischargedBN_ok_pred entriesBN_2 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p3 : dischargedBN_ok_pred entriesBN_3 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p4 : dischargedBN_ok_pred entriesBN_4 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p5 : dischargedBN_ok_pred entriesBN_5 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p6 : dischargedBN_ok_pred entriesBN_6 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p7 : dischargedBN_ok_pred entriesBN_7 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p8 : dischargedBN_ok_pred entriesBN_8 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p9 : dischargedBN_ok_pred entriesBN_9 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p10 : dischargedBN_ok_pred entriesBN_10 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p11 : dischargedBN_ok_pred entriesBN_11 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p12 : dischargedBN_ok_pred entriesBN_12 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p13 : dischargedBN_ok_pred entriesBN_13 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p14 : dischargedBN_ok_pred entriesBN_14 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p15 : dischargedBN_ok_pred entriesBN_15 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p16 : dischargedBN_ok_pred entriesBN_16 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p17 : dischargedBN_ok_pred entriesBN_17 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p18 : dischargedBN_ok_pred entriesBN_18 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p19 : dischargedBN_ok_pred entriesBN_19 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p20 : dischargedBN_ok_pred entriesBN_20 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p21 : dischargedBN_ok_pred entriesBN_21 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p22 : dischargedBN_ok_pred entriesBN_22 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p23 : dischargedBN_ok_pred entriesBN_23 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p24 : dischargedBN_ok_pred entriesBN_24 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p25 : dischargedBN_ok_pred entriesBN_25 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p26 : dischargedBN_ok_pred entriesBN_26 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p27 : dischargedBN_ok_pred entriesBN_27 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p28 : dischargedBN_ok_pred entriesBN_28 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p29 : dischargedBN_ok_pred entriesBN_29 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p30 : dischargedBN_ok_pred entriesBN_30 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_p31 : dischargedBN_ok_pred entriesBN_31 = true := by prawitz_kernel_rfl
private theorem dischargedBN_ok_nil : ([] : List PanelEntry15To19).all dischargedBN_ok_pred = true := rfl

theorem dischargedBN_ok :
    checkSharpPanelCoverDischarged15To19 suppTbl ⟨819, 2000⟩ ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ ⟨0, 1⟩ (some ⟨93, 250⟩)
      initChainBN extraExports_BN 12 (34 / 100) (66 / 100) entriesBN specsBN = true :=
  mk_sharp_discharged dischargedBN_ok_grid (all_cons_true dischargedBN_ok_p0 (all_cons_true dischargedBN_ok_p1 (all_cons_true dischargedBN_ok_p2 (all_cons_true dischargedBN_ok_p3 (all_cons_true dischargedBN_ok_p4 (all_cons_true dischargedBN_ok_p5 (all_cons_true dischargedBN_ok_p6 (all_cons_true dischargedBN_ok_p7 (all_cons_true dischargedBN_ok_p8 (all_cons_true dischargedBN_ok_p9 (all_cons_true dischargedBN_ok_p10 (all_cons_true dischargedBN_ok_p11 (all_cons_true dischargedBN_ok_p12 (all_cons_true dischargedBN_ok_p13 (all_cons_true dischargedBN_ok_p14 (all_cons_true dischargedBN_ok_p15 (all_cons_true dischargedBN_ok_p16 (all_cons_true dischargedBN_ok_p17 (all_cons_true dischargedBN_ok_p18 (all_cons_true dischargedBN_ok_p19 (all_cons_true dischargedBN_ok_p20 (all_cons_true dischargedBN_ok_p21 (all_cons_true dischargedBN_ok_p22 (all_cons_true dischargedBN_ok_p23 (all_cons_true dischargedBN_ok_p24 (all_cons_true dischargedBN_ok_p25 (all_cons_true dischargedBN_ok_p26 (all_cons_true dischargedBN_ok_p27 (all_cons_true dischargedBN_ok_p28 (all_cons_true dischargedBN_ok_p29 (all_cons_true dischargedBN_ok_p30 (all_cons_true dischargedBN_ok_p31 dischargedBN_ok_nil))))))))))))))))))))))))))))))))

end BerryEsseen.Data.Finite12To14.N12

end

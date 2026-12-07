module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_34 : SInt := ⟨false, 391993311566327971⟩
private def pu_BN_34 : SInt := ⟨false, 403522526612396442⟩
private def mu_BN_34 : SInt := ⟨false, 549908509700539516⟩

@[expose] def exp_BN_34 : DirectPanelExports1011 :=
  { dBoxHi := ⟨14578201, 10000000⟩, alInit := ⟨3703077, 10000000⟩, blInit := ⟨5097151, 5000000⟩, mlInit := ⟨2186737, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 192013, 2500000⟩, bOutHi := ⟨false, 3072211, 10000000⟩,
    hMinusOut := ⟨17198471, 10000000⟩, hPlusOut := ⟨2936119, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 533229, 500000⟩, fPlus := ⟨false, 90461, 125000⟩, fMinus := ⟨false, 626469, 500000⟩, qBudget := ⟨356147, 1000000⟩ },
      { a := ⟨false, 1125357, 1000000⟩, fPlus := ⟨false, 90461, 125000⟩, fMinus := ⟨false, 626469, 500000⟩, qBudget := ⟨207821, 500000⟩ },
      { a := ⟨false, 266723, 250000⟩, fPlus := ⟨false, 72367, 100000⟩, fMinus := ⟨false, 250691, 200000⟩, qBudget := ⟨356411, 1000000⟩ },
      { a := ⟨false, 45033, 40000⟩, fPlus := ⟨false, 72367, 100000⟩, fMinus := ⟨false, 250691, 200000⟩, qBudget := ⟨207959, 500000⟩ },
      { a := ⟨false, 1010699, 1000000⟩, fPlus := ⟨false, 144649, 200000⟩, fMinus := ⟨false, 632609, 500000⟩, qBudget := ⟨362417, 1000000⟩ },
      { a := ⟨false, 533707, 500000⟩, fPlus := ⟨false, 144649, 200000⟩, fMinus := ⟨false, 632609, 500000⟩, qBudget := ⟨422197, 1000000⟩ }
    ] }

private def p34_BN_t_1 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty)

private theorem p34_BN_ok_1 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_1 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_2 : FiniteInitTree4 :=
  .leafEmpty

private theorem p34_BN_ok_2 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_2 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_3 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk)) .leafEmpty))))) .leafEmpty) .leafEmpty)

private theorem p34_BN_ok_3 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_3 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_4 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ .leafOk .leafEmpty)) .leafEmpty)) .leafEmpty)) .leafEmpty) .leafEmpty)

private theorem p34_BN_ok_4 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_4 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_5 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk))))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)))))))

private theorem p34_BN_ok_5 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p34_BN_t_5 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_6 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)))) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 169, 320⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)) .leafEmpty)))))

private theorem p34_BN_ok_6 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p34_BN_t_6 = true := by
  prawitz_kernel_rfl

private def p34_BN_t_7 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p34_BN_t_5 p34_BN_t_6

private theorem p34_BN_ok_7 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_7 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p34_BN_ok_5 p34_BN_ok_6

private def p34_BN_t_8 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p34_BN_t_4 p34_BN_t_7

private theorem p34_BN_ok_8 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_8 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p34_BN_ok_4 p34_BN_ok_7

private def p34_BN_t_9 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p34_BN_t_3 p34_BN_t_8

private theorem p34_BN_ok_9 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_9 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p34_BN_ok_3 p34_BN_ok_8

private def p34_BN_t_10 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p34_BN_t_2 p34_BN_t_9

private theorem p34_BN_ok_10 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p34_BN_t_10 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p34_BN_ok_2 p34_BN_ok_9

private def p34_BN_t_11 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p34_BN_t_1 p34_BN_t_10

private theorem p34_BN_ok_11 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_34 pu_BN_34 mu_BN_34 c0_BN cap_BN exp_BN_34 rootBox1011_BN p34_BN_t_11 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p34_BN_ok_1 p34_BN_ok_10

def entry_BN_34 : DirectPanelEntry1011 :=
  ⟨⟨17, 50⟩, ⟨7, 20⟩, .panel 8 4 exp_BN_34 (some 64) none false p34_BN_t_11⟩

theorem entry_BN_34_bounds : entry_BN_34.pL = ⟨17, 50⟩ ∧ entry_BN_34.pU = ⟨7, 20⟩ := ⟨rfl, rfl⟩

theorem entry_BN_34_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_34 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p34_BN_ok_11 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

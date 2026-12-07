module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_35 : SInt := ⟨false, 403522526612396441⟩
private def pu_BN_35 : SInt := ⟨false, 415051741658464912⟩
private def mu_BN_35 : SInt := ⟨false, 553402322211286550⟩

@[expose] def exp_BN_35 : DirectPanelExports1011 :=
  { dBoxHi := ⟨652279, 400000⟩, alInit := ⟨3426303, 10000000⟩, blInit := ⟨4898577, 5000000⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 192013, 5000000⟩, bOutHi := ⟨false, 3072211, 10000000⟩,
    hMinusOut := ⟨17380443, 10000000⟩, hPlusOut := ⟨12515237, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 221199, 200000⟩, fPlus := ⟨false, 13923, 15625⟩, fMinus := ⟨false, 275131, 200000⟩, qBudget := ⟨165459, 500000⟩ },
      { a := ⟨false, 1160723, 1000000⟩, fPlus := ⟨false, 13923, 15625⟩, fMinus := ⟨false, 275131, 200000⟩, qBudget := ⟨390259, 1000000⟩ },
      { a := ⟨false, 1106449, 1000000⟩, fPlus := ⟨false, 11139, 12500⟩, fMinus := ⟨false, 1376221, 1000000⟩, qBudget := ⟨165591, 500000⟩ },
      { a := ⟨false, 1161209, 1000000⟩, fPlus := ⟨false, 11139, 12500⟩, fMinus := ⟨false, 1376221, 1000000⟩, qBudget := ⟨78107, 200000⟩ },
      { a := ⟨false, 264179, 250000⟩, fPlus := ⟨false, 892223, 1000000⟩, fMinus := ⟨false, 1389097, 1000000⟩, qBudget := ⟨84297, 250000⟩ },
      { a := ⟨false, 277369, 250000⟩, fPlus := ⟨false, 892223, 1000000⟩, fMinus := ⟨false, 1389097, 1000000⟩, qBudget := ⟨198407, 500000⟩ }
    ] }

private def p35_BN_t_14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty)

private theorem p35_BN_ok_14 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_14 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_15 : FiniteInitTree4 :=
  .leafEmpty

private theorem p35_BN_ok_15 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_15 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_16 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 64⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))) .leafOk)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p35_BN_ok_16 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_16 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_17 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)))

private theorem p35_BN_ok_17 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_17 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_18 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p35_BN_t_16 p35_BN_t_17

private theorem p35_BN_ok_18 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_18 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_16 p35_BN_ok_17

private def p35_BN_t_19 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) .leafEmpty)

private theorem p35_BN_ok_19 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_19 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_20 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))))))))

private theorem p35_BN_ok_20 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p35_BN_t_20 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_21 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty))))

private theorem p35_BN_ok_21 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p35_BN_t_21 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_22 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 169, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 169, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) .leafEmpty))))

private theorem p35_BN_ok_22 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p35_BN_t_22 = true := by
  prawitz_kernel_rfl

private def p35_BN_t_23 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p35_BN_t_21 p35_BN_t_22

private theorem p35_BN_ok_23 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p35_BN_t_23 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_21 p35_BN_ok_22

private def p35_BN_t_24 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p35_BN_t_20 p35_BN_t_23

private theorem p35_BN_ok_24 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_24 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_20 p35_BN_ok_23

private def p35_BN_t_25 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p35_BN_t_19 p35_BN_t_24

private theorem p35_BN_ok_25 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_25 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_19 p35_BN_ok_24

private def p35_BN_t_26 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p35_BN_t_18 p35_BN_t_25

private theorem p35_BN_ok_26 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_26 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_18 p35_BN_ok_25

private def p35_BN_t_27 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p35_BN_t_15 p35_BN_t_26

private theorem p35_BN_ok_27 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p35_BN_t_27 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_15 p35_BN_ok_26

private def p35_BN_t_28 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p35_BN_t_14 p35_BN_t_27

private theorem p35_BN_ok_28 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_35 pu_BN_35 mu_BN_35 c0_BN cap_BN exp_BN_35 rootBox1011_BN p35_BN_t_28 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p35_BN_ok_14 p35_BN_ok_27

def entry_BN_35 : DirectPanelEntry1011 :=
  ⟨⟨7, 20⟩, ⟨9, 25⟩, .panel 8 4 exp_BN_35 (some 68) none false p35_BN_t_28⟩

theorem entry_BN_35_bounds : entry_BN_35.pL = ⟨7, 20⟩ ∧ entry_BN_35.pU = ⟨9, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_35_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_35 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p35_BN_ok_28 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

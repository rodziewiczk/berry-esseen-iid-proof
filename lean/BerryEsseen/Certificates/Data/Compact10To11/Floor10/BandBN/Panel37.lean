module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_37 : SInt := ⟨false, 426580956704533381⟩
private def pu_BN_37 : SInt := ⟨false, 438110171750601851⟩
private def mu_BN_37 : SInt := ⟨false, 559612469309723459⟩

@[expose] def exp_BN_37 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8255859, 5000000⟩, alInit := ⟨1690587, 5000000⟩, blInit := ⟨579879, 625000⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 192013, 5000000⟩, bOutHi := ⟨false, 3072211, 10000000⟩,
    hMinusOut := ⟨17905499, 10000000⟩, hPlusOut := ⟨816879, 625000⟩,
    boxQuads := [
      { a := ⟨false, 1104159, 1000000⟩, fPlus := ⟨false, 468461, 500000⟩, fMinus := ⟨false, 662367, 500000⟩, qBudget := ⟨167451, 500000⟩ },
      { a := ⟨false, 72281, 62500⟩, fPlus := ⟨false, 468461, 500000⟩, fMinus := ⟨false, 662367, 500000⟩, qBudget := ⟨15771, 40000⟩ },
      { a := ⟨false, 1104611, 1000000⟩, fPlus := ⟨false, 468507, 500000⟩, fMinus := ⟨false, 1325269, 1000000⟩, qBudget := ⟨167583, 500000⟩ },
      { a := ⟨false, 1156979, 1000000⟩, fPlus := ⟨false, 468507, 500000⟩, fMinus := ⟨false, 1325269, 1000000⟩, qBudget := ⟨394551, 1000000⟩ },
      { a := ⟨false, 527427, 500000⟩, fPlus := ⟨false, 9391, 10000⟩, fMinus := ⟨false, 267489, 200000⟩, qBudget := ⟨85293, 250000⟩ },
      { a := ⟨false, 110519, 100000⟩, fPlus := ⟨false, 9391, 10000⟩, fMinus := ⟨false, 267489, 200000⟩, qBudget := ⟨40083, 100000⟩ }
    ] }

private def p37_BN_t_42 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)))

private theorem p37_BN_ok_42 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_42 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_43 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p37_BN_ok_43 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_43 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_44 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk))))

private theorem p37_BN_ok_44 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p37_BN_t_44 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_45 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 64⟩ .leafEmpty .leafOk)) .leafOk)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)))))

private theorem p37_BN_ok_45 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p37_BN_t_45 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_46 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p37_BN_t_44 p37_BN_t_45

private theorem p37_BN_ok_46 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p37_BN_t_46 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_44 p37_BN_ok_45

private def p37_BN_t_47 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)))))

private theorem p37_BN_ok_47 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p37_BN_t_47 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_48 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p37_BN_t_46 p37_BN_t_47

private theorem p37_BN_ok_48 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_48 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_46 p37_BN_ok_47

private def p37_BN_t_49 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))) .leafEmpty)))

private theorem p37_BN_ok_49 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_49 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_50 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p37_BN_t_48 p37_BN_t_49

private theorem p37_BN_ok_50 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_50 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_48 p37_BN_ok_49

private def p37_BN_t_51 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ .leafOk .leafEmpty)) .leafOk)) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty))

private theorem p37_BN_ok_51 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_51 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_52 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty))))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)))))))

private theorem p37_BN_ok_52 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p37_BN_t_52 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_53 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk)) .leafEmpty))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty)))))

private theorem p37_BN_ok_53 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p37_BN_t_53 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_54 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 169, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 169, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 64⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p37_BN_ok_54 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p37_BN_t_54 = true := by
  prawitz_kernel_rfl

private def p37_BN_t_55 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p37_BN_t_53 p37_BN_t_54

private theorem p37_BN_ok_55 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p37_BN_t_55 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_53 p37_BN_ok_54

private def p37_BN_t_56 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p37_BN_t_52 p37_BN_t_55

private theorem p37_BN_ok_56 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_56 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_52 p37_BN_ok_55

private def p37_BN_t_57 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p37_BN_t_51 p37_BN_t_56

private theorem p37_BN_ok_57 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_57 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_51 p37_BN_ok_56

private def p37_BN_t_58 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p37_BN_t_50 p37_BN_t_57

private theorem p37_BN_ok_58 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_58 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_50 p37_BN_ok_57

private def p37_BN_t_59 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p37_BN_t_43 p37_BN_t_58

private theorem p37_BN_ok_59 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p37_BN_t_59 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_43 p37_BN_ok_58

private def p37_BN_t_60 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p37_BN_t_42 p37_BN_t_59

private theorem p37_BN_ok_60 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_37 pu_BN_37 mu_BN_37 c0_BN cap_BN exp_BN_37 rootBox1011_BN p37_BN_t_60 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p37_BN_ok_42 p37_BN_ok_59

def entry_BN_37 : DirectPanelEntry1011 :=
  ⟨⟨37, 100⟩, ⟨19, 50⟩, .panel 8 4 exp_BN_37 (some 72) none false p37_BN_t_60⟩

theorem entry_BN_37_bounds : entry_BN_37.pL = ⟨37, 100⟩ ∧ entry_BN_37.pU = ⟨19, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_37_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_37 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p37_BN_ok_60 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

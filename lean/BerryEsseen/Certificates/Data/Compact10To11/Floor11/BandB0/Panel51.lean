module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_51 : SInt := ⟨false, 587989967349491957⟩
private def pu_B0_51 : SInt := ⟨false, 599519182395560428⟩
private def mu_B0_51 : SInt := ⟨false, 576345448621441339⟩

@[expose] def exp_B0_51 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8278093, 10000000⟩, alInit := ⟨7776983, 10000000⟩, blInit := ⟨4455267, 5000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 1582857, 10000000⟩,
    hMinusOut := ⟨5101231, 5000000⟩, hPlusOut := ⟨843557, 1000000⟩,
    boxQuads := [
      { a := ⟨false, 2768623, 5000000⟩, fPlus := ⟨false, 1631359, 5000000⟩, fMinus := ⟨false, 3808543, 10000000⟩, qBudget := ⟨2826917, 5000000⟩ },
      { a := ⟨false, 221501, 400000⟩, fPlus := ⟨false, 3262867, 10000000⟩, fMinus := ⟨false, 3808801, 10000000⟩, qBudget := ⟨2827117, 5000000⟩ },
      { a := ⟨false, 2258489, 5000000⟩, fPlus := ⟨false, 1645387, 5000000⟩, fMinus := ⟨false, 1933629, 5000000⟩, qBudget := ⟨5722401, 10000000⟩ }
    ] }

private def p51_B0_t_421 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))))

private theorem p51_B0_ok_421 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_421 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_422 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ .leafEmpty .leafEmpty)

private theorem p51_B0_ok_422 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_422 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_423 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))))))

private theorem p51_B0_ok_423 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_423 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_424 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty))) .leafEmpty))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p51_B0_ok_424 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_424 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_425 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem p51_B0_ok_425 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_425 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_426 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))))))

private theorem p51_B0_ok_426 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_426 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_427 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))))

private theorem p51_B0_ok_427 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p51_B0_t_427 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_428 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))))

private theorem p51_B0_ok_428 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p51_B0_t_428 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_429 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p51_B0_t_427 p51_B0_t_428

private theorem p51_B0_ok_429 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_429 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_427 p51_B0_ok_428

private def p51_B0_t_430 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p51_B0_t_426 p51_B0_t_429

private theorem p51_B0_ok_430 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_430 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_426 p51_B0_ok_429

private def p51_B0_t_431 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p51_B0_t_425 p51_B0_t_430

private theorem p51_B0_ok_431 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_431 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_425 p51_B0_ok_430

private def p51_B0_t_432 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p51_B0_ok_432 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_432 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_433 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))

private theorem p51_B0_ok_433 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_433 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_434 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p51_B0_ok_434 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_434 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_435 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p51_B0_t_433 p51_B0_t_434

private theorem p51_B0_ok_435 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_435 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_433 p51_B0_ok_434

private def p51_B0_t_436 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p51_B0_t_432 p51_B0_t_435

private theorem p51_B0_ok_436 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_436 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_432 p51_B0_ok_435

private def p51_B0_t_437 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_431 p51_B0_t_436

private theorem p51_B0_ok_437 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_437 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_431 p51_B0_ok_436

private def p51_B0_t_438 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p51_B0_t_424 p51_B0_t_437

private theorem p51_B0_ok_438 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_438 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_424 p51_B0_ok_437

private def p51_B0_t_439 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p51_B0_t_423 p51_B0_t_438

private theorem p51_B0_ok_439 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_439 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_423 p51_B0_ok_438

private def p51_B0_t_440 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p51_B0_t_422 p51_B0_t_439

private theorem p51_B0_ok_440 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_440 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_422 p51_B0_ok_439

private def p51_B0_t_441 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p51_B0_t_421 p51_B0_t_440

private theorem p51_B0_ok_441 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_441 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_421 p51_B0_ok_440

private def p51_B0_t_442 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_442 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_442 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_443 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)))

private theorem p51_B0_ok_443 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_443 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_444 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_444 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_444 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_445 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty)))) .leafEmpty)

private theorem p51_B0_ok_445 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_445 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_446 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty))) .leafEmpty)

private theorem p51_B0_ok_446 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_446 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_447 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_445 p51_B0_t_446

private theorem p51_B0_ok_447 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_447 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_445 p51_B0_ok_446

private def p51_B0_t_448 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p51_B0_t_444 p51_B0_t_447

private theorem p51_B0_ok_448 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_448 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_444 p51_B0_ok_447

private def p51_B0_t_449 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p51_B0_t_443 p51_B0_t_448

private theorem p51_B0_ok_449 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_449 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_443 p51_B0_ok_448

private def p51_B0_t_450 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_450 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_450 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_451 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p51_B0_t_449 p51_B0_t_450

private theorem p51_B0_ok_451 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_451 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_449 p51_B0_ok_450

private def p51_B0_t_452 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p51_B0_t_442 p51_B0_t_451

private theorem p51_B0_ok_452 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_452 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_442 p51_B0_ok_451

private def p51_B0_t_453 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p51_B0_t_441 p51_B0_t_452

private theorem p51_B0_ok_453 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_453 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_441 p51_B0_ok_452

private def p51_B0_t_454 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_454 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_454 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_455 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p51_B0_ok_455 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_455 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_456 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))))) .leafEmpty))

private theorem p51_B0_ok_456 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_456 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_457 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_457 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_457 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_458 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))))))

private theorem p51_B0_ok_458 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_458 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_459 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem p51_B0_ok_459 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_459 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_460 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p51_B0_t_458 p51_B0_t_459

private theorem p51_B0_ok_460 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_460 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_458 p51_B0_ok_459

private def p51_B0_t_461 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p51_B0_t_457 p51_B0_t_460

private theorem p51_B0_ok_461 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_461 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_457 p51_B0_ok_460

private def p51_B0_t_462 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_456 p51_B0_t_461

private theorem p51_B0_ok_462 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_462 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_456 p51_B0_ok_461

private def p51_B0_t_463 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_463 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_463 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_464 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p51_B0_t_462 p51_B0_t_463

private theorem p51_B0_ok_464 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_464 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_462 p51_B0_ok_463

private def p51_B0_t_465 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p51_B0_t_455 p51_B0_t_464

private theorem p51_B0_ok_465 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_465 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_455 p51_B0_ok_464

private def p51_B0_t_466 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p51_B0_t_454 p51_B0_t_465

private theorem p51_B0_ok_466 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_466 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_454 p51_B0_ok_465

private def p51_B0_t_467 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_467 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_467 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_468 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p51_B0_t_466 p51_B0_t_467

private theorem p51_B0_ok_468 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_468 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_466 p51_B0_ok_467

private def p51_B0_t_469 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))))))) .leafEmpty)

private theorem p51_B0_ok_469 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_469 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_470 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))))))

private theorem p51_B0_ok_470 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_470 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_471 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)))))

private theorem p51_B0_ok_471 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p51_B0_t_471 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_472 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))))

private theorem p51_B0_ok_472 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p51_B0_t_472 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_473 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p51_B0_t_471 p51_B0_t_472

private theorem p51_B0_ok_473 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_473 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_471 p51_B0_ok_472

private def p51_B0_t_474 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p51_B0_t_470 p51_B0_t_473

private theorem p51_B0_ok_474 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_474 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_470 p51_B0_ok_473

private def p51_B0_t_475 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) .leafEmpty))))

private theorem p51_B0_ok_475 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_475 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_476 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p51_B0_t_474 p51_B0_t_475

private theorem p51_B0_ok_476 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_476 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_474 p51_B0_ok_475

private def p51_B0_t_477 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_469 p51_B0_t_476

private theorem p51_B0_ok_477 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_477 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_469 p51_B0_ok_476

private def p51_B0_t_478 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p51_B0_ok_478 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_478 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_479 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))))) .leafEmpty)

private theorem p51_B0_ok_479 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_479 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_480 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty))))))

private theorem p51_B0_ok_480 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_480 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_481 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty))))))

private theorem p51_B0_ok_481 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_481 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_482 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p51_B0_t_480 p51_B0_t_481

private theorem p51_B0_ok_482 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_482 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_480 p51_B0_ok_481

private def p51_B0_t_483 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p51_B0_t_479 p51_B0_t_482

private theorem p51_B0_ok_483 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_483 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_479 p51_B0_ok_482

private def p51_B0_t_484 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_478 p51_B0_t_483

private theorem p51_B0_ok_484 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_484 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_478 p51_B0_ok_483

private def p51_B0_t_485 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p51_B0_t_477 p51_B0_t_484

private theorem p51_B0_ok_485 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p51_B0_t_485 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_477 p51_B0_ok_484

private def p51_B0_t_486 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem p51_B0_ok_486 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_486 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_487 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty)))

private theorem p51_B0_ok_487 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_487 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_488 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p51_B0_t_486 p51_B0_t_487

private theorem p51_B0_ok_488 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_488 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_486 p51_B0_ok_487

private def p51_B0_t_489 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))) .leafEmpty)) .leafEmpty))

private theorem p51_B0_ok_489 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_489 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_490 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p51_B0_t_488 p51_B0_t_489

private theorem p51_B0_ok_490 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_490 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_488 p51_B0_ok_489

private def p51_B0_t_491 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p51_B0_ok_491 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_491 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_492 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))))

private theorem p51_B0_ok_492 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p51_B0_t_492 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_493 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty))

private theorem p51_B0_ok_493 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p51_B0_t_493 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_494 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p51_B0_t_492 p51_B0_t_493

private theorem p51_B0_ok_494 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_494 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_492 p51_B0_ok_493

private def p51_B0_t_495 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p51_B0_t_491 p51_B0_t_494

private theorem p51_B0_ok_495 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_495 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_491 p51_B0_ok_494

private def p51_B0_t_496 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty) .leafEmpty))

private theorem p51_B0_ok_496 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_496 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_497 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p51_B0_t_495 p51_B0_t_496

private theorem p51_B0_ok_497 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_497 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_495 p51_B0_ok_496

private def p51_B0_t_498 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_490 p51_B0_t_497

private theorem p51_B0_ok_498 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_498 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_490 p51_B0_ok_497

private def p51_B0_t_499 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))

private theorem p51_B0_ok_499 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_499 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_500 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty))) .leafEmpty)

private theorem p51_B0_ok_500 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_500 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_501 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))) .leafEmpty)) .leafEmpty))

private theorem p51_B0_ok_501 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_501 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_502 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p51_B0_t_500 p51_B0_t_501

private theorem p51_B0_ok_502 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_502 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_500 p51_B0_ok_501

private def p51_B0_t_503 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p51_B0_t_499 p51_B0_t_502

private theorem p51_B0_ok_503 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_503 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_499 p51_B0_ok_502

private def p51_B0_t_504 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p51_B0_t_498 p51_B0_t_503

private theorem p51_B0_ok_504 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p51_B0_t_504 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_498 p51_B0_ok_503

private def p51_B0_t_505 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p51_B0_t_485 p51_B0_t_504

private theorem p51_B0_ok_505 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_505 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_485 p51_B0_ok_504

private def p51_B0_t_506 : FiniteInitTree4 :=
  .leafEmpty

private theorem p51_B0_ok_506 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_506 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_507 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p51_B0_t_505 p51_B0_t_506

private theorem p51_B0_ok_507 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_507 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_505 p51_B0_ok_506

private def p51_B0_t_508 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)) .leafEmpty)))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty))) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty))

private theorem p51_B0_ok_508 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_508 = true := by
  prawitz_kernel_rfl

private def p51_B0_t_509 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p51_B0_t_507 p51_B0_t_508

private theorem p51_B0_ok_509 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_509 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_507 p51_B0_ok_508

private def p51_B0_t_510 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p51_B0_t_468 p51_B0_t_509

private theorem p51_B0_ok_510 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p51_B0_t_510 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_468 p51_B0_ok_509

private def p51_B0_t_511 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p51_B0_t_453 p51_B0_t_510

private theorem p51_B0_ok_511 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_51 pu_B0_51 mu_B0_51 c0_B0 cap_B0 exp_B0_51 rootBox1011_B0 p51_B0_t_511 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p51_B0_ok_453 p51_B0_ok_510

def entry_B0_51 : DirectPanelEntry1011 :=
  ⟨⟨51, 100⟩, ⟨13, 25⟩, .panel 8 4 exp_B0_51 (some 76) (some 72) false p51_B0_t_511⟩

theorem entry_B0_51_bounds : entry_B0_51.pL = ⟨51, 100⟩ ∧ entry_B0_51.pU = ⟨13, 25⟩ := ⟨rfl, rfl⟩

theorem entry_B0_51_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_51 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p51_B0_ok_511 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_54 : SInt := ⟨false, 622577612487697367⟩
private def pu_B0_54 : SInt := ⟨false, 634106827533765837⟩
private def mu_B0_54 : SInt := ⟨false, 574613116934318777⟩

@[expose] def exp_B0_54 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7170983, 10000000⟩, alInit := ⟨2286801, 2500000⟩, blInit := ⟨8827077, 10000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨10124999, 10000000⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 791429, 10000000⟩, bOutHi := ⟨false, 474857, 5000000⟩,
    hMinusOut := ⟨6997643, 10000000⟩, hPlusOut := ⟨6402633, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 179491, 400000⟩, fPlus := ⟨false, 2936169, 10000000⟩, fMinus := ⟨false, 1345039, 5000000⟩, qBudget := ⟨714531, 1250000⟩ },
      { a := ⟨false, 2243727, 5000000⟩, fPlus := ⟨false, 1468143, 5000000⟩, fMinus := ⟨false, 1345121, 5000000⟩, qBudget := ⟨5716653, 10000000⟩ },
      { a := ⟨false, 1771447, 5000000⟩, fPlus := ⟨false, 2962779, 10000000⟩, fMinus := ⟨false, 2727357, 10000000⟩, qBudget := ⟨230297, 400000⟩ }
    ] }

private def p54_B0_t_404 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty)))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)))))

private theorem p54_B0_ok_404 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_404 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_405 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))

private theorem p54_B0_ok_405 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_405 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_406 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p54_B0_ok_406 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_406 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_407 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))))))

private theorem p54_B0_ok_407 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_407 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_408 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p54_B0_t_406 p54_B0_t_407

private theorem p54_B0_ok_408 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_408 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_406 p54_B0_ok_407

private def p54_B0_t_409 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty .leafEmpty))))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))))

private theorem p54_B0_ok_409 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_409 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_410 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty)

private theorem p54_B0_ok_410 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_410 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_411 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p54_B0_ok_411 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p54_B0_t_411 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_412 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem p54_B0_ok_412 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p54_B0_t_412 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_413 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p54_B0_t_411 p54_B0_t_412

private theorem p54_B0_ok_413 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_413 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_411 p54_B0_ok_412

private def p54_B0_t_414 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty)))

private theorem p54_B0_ok_414 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_414 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_415 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p54_B0_t_413 p54_B0_t_414

private theorem p54_B0_ok_415 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_415 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_413 p54_B0_ok_414

private def p54_B0_t_416 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p54_B0_t_410 p54_B0_t_415

private theorem p54_B0_ok_416 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_416 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_410 p54_B0_ok_415

private def p54_B0_t_417 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))

private theorem p54_B0_ok_417 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_417 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_418 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem p54_B0_ok_418 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_418 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_419 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))))

private theorem p54_B0_ok_419 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p54_B0_t_419 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_420 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) .leafEmpty))

private theorem p54_B0_ok_420 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p54_B0_t_420 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_421 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p54_B0_t_419 p54_B0_t_420

private theorem p54_B0_ok_421 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_421 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_419 p54_B0_ok_420

private def p54_B0_t_422 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p54_B0_t_418 p54_B0_t_421

private theorem p54_B0_ok_422 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_422 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_418 p54_B0_ok_421

private def p54_B0_t_423 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p54_B0_t_417 p54_B0_t_422

private theorem p54_B0_ok_423 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_423 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_417 p54_B0_ok_422

private def p54_B0_t_424 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_416 p54_B0_t_423

private theorem p54_B0_ok_424 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_424 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_416 p54_B0_ok_423

private def p54_B0_t_425 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p54_B0_t_409 p54_B0_t_424

private theorem p54_B0_ok_425 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_425 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_409 p54_B0_ok_424

private def p54_B0_t_426 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_408 p54_B0_t_425

private theorem p54_B0_ok_426 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_426 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_408 p54_B0_ok_425

private def p54_B0_t_427 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p54_B0_t_405 p54_B0_t_426

private theorem p54_B0_ok_427 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_427 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_405 p54_B0_ok_426

private def p54_B0_t_428 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p54_B0_t_404 p54_B0_t_427

private theorem p54_B0_ok_428 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_428 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_404 p54_B0_ok_427

private def p54_B0_t_429 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_429 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_429 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_430 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)))) .leafEmpty)))

private theorem p54_B0_ok_430 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_430 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_431 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty)))

private theorem p54_B0_ok_431 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_431 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_432 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_430 p54_B0_t_431

private theorem p54_B0_ok_432 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_432 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_430 p54_B0_ok_431

private def p54_B0_t_433 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_433 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_433 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_434 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p54_B0_t_432 p54_B0_t_433

private theorem p54_B0_ok_434 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_434 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_432 p54_B0_ok_433

private def p54_B0_t_435 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p54_B0_t_429 p54_B0_t_434

private theorem p54_B0_ok_435 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_435 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_429 p54_B0_ok_434

private def p54_B0_t_436 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_B0_t_428 p54_B0_t_435

private theorem p54_B0_ok_436 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_436 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_428 p54_B0_ok_435

private def p54_B0_t_437 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_437 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_437 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_438 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))) .leafEmpty))) .leafEmpty)

private theorem p54_B0_ok_438 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_438 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_439 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty))

private theorem p54_B0_ok_439 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_439 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_440 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty))) .leafEmpty))

private theorem p54_B0_ok_440 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_440 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_441 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_439 p54_B0_t_440

private theorem p54_B0_ok_441 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_441 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_439 p54_B0_ok_440

private def p54_B0_t_442 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_442 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_442 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_443 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p54_B0_t_441 p54_B0_t_442

private theorem p54_B0_ok_443 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_443 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_441 p54_B0_ok_442

private def p54_B0_t_444 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_438 p54_B0_t_443

private theorem p54_B0_ok_444 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_444 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_438 p54_B0_ok_443

private def p54_B0_t_445 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p54_B0_t_437 p54_B0_t_444

private theorem p54_B0_ok_445 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_445 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_437 p54_B0_ok_444

private def p54_B0_t_446 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_446 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_446 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_447 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p54_B0_t_445 p54_B0_t_446

private theorem p54_B0_ok_447 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_447 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_445 p54_B0_ok_446

private def p54_B0_t_448 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem p54_B0_ok_448 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_448 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_449 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p54_B0_ok_449 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p54_B0_t_449 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_450 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p54_B0_ok_450 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p54_B0_t_450 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_451 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p54_B0_t_449 p54_B0_t_450

private theorem p54_B0_ok_451 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_451 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_449 p54_B0_ok_450

private def p54_B0_t_452 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))))))

private theorem p54_B0_ok_452 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p54_B0_t_452 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_453 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)))))

private theorem p54_B0_ok_453 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p54_B0_t_453 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_454 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)))))

private theorem p54_B0_ok_454 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p54_B0_t_454 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_455 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ p54_B0_t_453 p54_B0_t_454

private theorem p54_B0_ok_455 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p54_B0_t_455 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_453 p54_B0_ok_454

private def p54_B0_t_456 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p54_B0_t_452 p54_B0_t_455

private theorem p54_B0_ok_456 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_456 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_452 p54_B0_ok_455

private def p54_B0_t_457 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p54_B0_t_451 p54_B0_t_456

private theorem p54_B0_ok_457 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_457 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_451 p54_B0_ok_456

private def p54_B0_t_458 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty))

private theorem p54_B0_ok_458 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_458 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_459 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p54_B0_t_457 p54_B0_t_458

private theorem p54_B0_ok_459 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_459 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_457 p54_B0_ok_458

private def p54_B0_t_460 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_448 p54_B0_t_459

private theorem p54_B0_ok_460 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_460 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_448 p54_B0_ok_459

private def p54_B0_t_461 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p54_B0_ok_461 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_461 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_462 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty)) .leafEmpty)))

private theorem p54_B0_ok_462 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_462 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_463 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_461 p54_B0_t_462

private theorem p54_B0_ok_463 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_463 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_461 p54_B0_ok_462

private def p54_B0_t_464 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p54_B0_t_460 p54_B0_t_463

private theorem p54_B0_ok_464 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_464 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_460 p54_B0_ok_463

private def p54_B0_t_465 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)

private theorem p54_B0_ok_465 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_465 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_466 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)) .leafEmpty)) .leafEmpty)

private theorem p54_B0_ok_466 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_466 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_467 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_465 p54_B0_t_466

private theorem p54_B0_ok_467 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_467 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_465 p54_B0_ok_466

private def p54_B0_t_468 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) .leafEmpty))

private theorem p54_B0_ok_468 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_468 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_469 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p54_B0_t_467 p54_B0_t_468

private theorem p54_B0_ok_469 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_469 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_467 p54_B0_ok_468

private def p54_B0_t_470 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_464 p54_B0_t_469

private theorem p54_B0_ok_470 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_470 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_464 p54_B0_ok_469

private def p54_B0_t_471 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_471 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_471 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_472 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p54_B0_t_470 p54_B0_t_471

private theorem p54_B0_ok_472 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_472 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_470 p54_B0_ok_471

private def p54_B0_t_473 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)

private theorem p54_B0_ok_473 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_473 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_474 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p54_B0_t_472 p54_B0_t_473

private theorem p54_B0_ok_474 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_474 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_472 p54_B0_ok_473

private def p54_B0_t_475 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_B0_t_447 p54_B0_t_474

private theorem p54_B0_ok_475 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_475 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_447 p54_B0_ok_474

private def p54_B0_t_476 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p54_B0_t_436 p54_B0_t_475

private theorem p54_B0_ok_476 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 rootBox1011_B0 p54_B0_t_476 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_436 p54_B0_ok_475

def entry_B0_54 : DirectPanelEntry1011 :=
  ⟨⟨27, 50⟩, ⟨11, 20⟩, .panel 8 4 exp_B0_54 (some 76) (some 64) false p54_B0_t_476⟩

theorem entry_B0_54_bounds : entry_B0_54.pL = ⟨27, 50⟩ ∧ entry_B0_54.pU = ⟨11, 20⟩ := ⟨rfl, rfl⟩

theorem entry_B0_54_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_54 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p54_B0_ok_476 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

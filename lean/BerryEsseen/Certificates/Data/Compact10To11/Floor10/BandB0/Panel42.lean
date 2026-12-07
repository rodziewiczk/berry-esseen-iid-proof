module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_42 : SInt := ⟨false, 484227031934875729⟩
private def pu_B0_42 : SInt := ⟨false, 495756246980944200⟩
private def mu_B0_42 : SInt := ⟨false, 570783480635943845⟩

@[expose] def exp_B0_42 : DirectPanelExports1011 :=
  { dBoxHi := ⟨12302749, 10000000⟩, alInit := ⟨982139, 2000000⟩, blInit := ⟨8864357, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨false, 0, 1⟩, bOutHi := ⟨false, 2215999, 10000000⟩,
    hMinusOut := ⟨1970589, 1250000⟩, hPlusOut := ⟨12394283, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 828757, 1000000⟩, fPlus := ⟨false, 10949, 15625⟩, fMinus := ⟨false, 442291, 500000⟩, qBudget := ⟨55957, 200000⟩ },
      { a := ⟨false, 228133, 250000⟩, fPlus := ⟨false, 10949, 15625⟩, fMinus := ⟨false, 442291, 500000⟩, qBudget := ⟨79873, 200000⟩ },
      { a := ⟨false, 207267, 250000⟩, fPlus := ⟨false, 700799, 1000000⟩, fMinus := ⟨false, 221221, 250000⟩, qBudget := ⟨11201, 40000⟩ },
      { a := ⟨false, 228223, 250000⟩, fPlus := ⟨false, 700799, 1000000⟩, fMinus := ⟨false, 221221, 250000⟩, qBudget := ⟨399629, 1000000⟩ },
      { a := ⟨false, 187547, 250000⟩, fPlus := ⟨false, 70317, 100000⟩, fMinus := ⟨false, 224077, 250000⟩, qBudget := ⟨57817, 200000⟩ },
      { a := ⟨false, 413403, 500000⟩, fPlus := ⟨false, 70317, 100000⟩, fMinus := ⟨false, 224077, 250000⟩, qBudget := ⟨81919, 200000⟩ }
    ] }

private def p42_B0_t_68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty))))) .leafEmpty))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem p42_B0_ok_68 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_68 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_69 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p42_B0_ok_69 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_69 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_70 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ .leafOk (.split 3 ⟨false, 41, 88⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty))))))

private theorem p42_B0_ok_70 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p42_B0_t_70 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_71 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk))))))

private theorem p42_B0_ok_71 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p42_B0_t_71 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_72 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p42_B0_t_70 p42_B0_t_71

private theorem p42_B0_ok_72 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p42_B0_t_72 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_70 p42_B0_ok_71

private def p42_B0_t_73 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ .leafOk (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafOk .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafEmpty) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))))

private theorem p42_B0_ok_73 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p42_B0_t_73 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_74 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p42_B0_t_72 p42_B0_t_73

private theorem p42_B0_ok_74 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_74 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_72 p42_B0_ok_73

private def p42_B0_t_75 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem p42_B0_ok_75 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_75 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_76 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p42_B0_t_74 p42_B0_t_75

private theorem p42_B0_ok_76 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_76 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_74 p42_B0_ok_75

private def p42_B0_t_77 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ .leafOk .leafEmpty))) .leafEmpty))

private theorem p42_B0_ok_77 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_77 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_78 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))))))

private theorem p42_B0_ok_78 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p42_B0_t_78 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_79 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem p42_B0_ok_79 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 789, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p42_B0_t_79 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_80 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem p42_B0_ok_80 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 789, 2000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p42_B0_t_80 = true := by
  prawitz_kernel_rfl

private def p42_B0_t_81 : FiniteInitTree4 := .split 2 ⟨false, 789, 2000⟩ p42_B0_t_79 p42_B0_t_80

private theorem p42_B0_ok_81 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p42_B0_t_81 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 789, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 789, 2000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_79 p42_B0_ok_80

private def p42_B0_t_82 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p42_B0_t_78 p42_B0_t_81

private theorem p42_B0_ok_82 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_82 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_78 p42_B0_ok_81

private def p42_B0_t_83 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p42_B0_t_77 p42_B0_t_82

private theorem p42_B0_ok_83 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_83 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_77 p42_B0_ok_82

private def p42_B0_t_84 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p42_B0_t_76 p42_B0_t_83

private theorem p42_B0_ok_84 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_84 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_76 p42_B0_ok_83

private def p42_B0_t_85 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p42_B0_t_69 p42_B0_t_84

private theorem p42_B0_ok_85 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p42_B0_t_85 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_69 p42_B0_ok_84

private def p42_B0_t_86 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p42_B0_t_68 p42_B0_t_85

private theorem p42_B0_ok_86 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_42 pu_B0_42 mu_B0_42 c0_B0 cap_B0 exp_B0_42 rootBox1011_B0 p42_B0_t_86 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_B0_ok_68 p42_B0_ok_85

def entry_B0_42 : DirectPanelEntry1011 :=
  ⟨⟨21, 50⟩, ⟨43, 100⟩, .panel 8 4 exp_B0_42 (some 68) (some 88) false p42_B0_t_86⟩

theorem entry_B0_42_bounds : entry_B0_42.pL = ⟨21, 50⟩ ∧ entry_B0_42.pU = ⟨43, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_42_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_42 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p42_B0_ok_86 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

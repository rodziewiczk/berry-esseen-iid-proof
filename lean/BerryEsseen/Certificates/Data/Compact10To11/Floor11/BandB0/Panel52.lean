module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_52 : SInt := ⟨false, 599519182395560427⟩
private def pu_B0_52 : SInt := ⟨false, 611048397441628898⟩
private def mu_B0_52 : SInt := ⟨false, 575999399086418321⟩

@[expose] def exp_B0_52 : DirectPanelExports1011 :=
  { dBoxHi := ⟨932277, 1250000⟩, alInit := ⟨8363509, 10000000⟩, blInit := ⟨2220841, 2500000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 474857, 5000000⟩, bOutHi := ⟨false, 633143, 5000000⟩,
    hMinusOut := ⟨4660377, 5000000⟩, hPlusOut := ⟨1021757, 1250000⟩,
    boxQuads := [
      { a := ⟨false, 5049327, 10000000⟩, fPlus := ⟨false, 3256889, 10000000⟩, fMinus := ⟨false, 3428563, 10000000⟩, qBudget := ⟨5653271, 10000000⟩ },
      { a := ⟨false, 126239, 250000⟩, fPlus := ⟨false, 3257039, 10000000⟩, fMinus := ⟨false, 1714393, 5000000⟩, qBudget := ⟨5653671, 10000000⟩ },
      { a := ⟨false, 251159, 625000⟩, fPlus := ⟨false, 821081, 2500000⟩, fMinus := ⟨false, 1739617, 5000000⟩, qBudget := ⟨1139131, 2000000⟩ }
    ] }

private def p52_B0_t_512 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))))

private theorem p52_B0_ok_512 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_512 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_513 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ .leafEmpty (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p52_B0_ok_513 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_513 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_514 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))))))

private theorem p52_B0_ok_514 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_514 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_515 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p52_B0_ok_515 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_515 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_516 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem p52_B0_ok_516 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_516 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_517 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))))))

private theorem p52_B0_ok_517 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_517 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_518 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))))

private theorem p52_B0_ok_518 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p52_B0_t_518 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_519 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)))))

private theorem p52_B0_ok_519 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p52_B0_t_519 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_520 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p52_B0_t_518 p52_B0_t_519

private theorem p52_B0_ok_520 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_520 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_518 p52_B0_ok_519

private def p52_B0_t_521 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p52_B0_t_517 p52_B0_t_520

private theorem p52_B0_ok_521 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_521 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_517 p52_B0_ok_520

private def p52_B0_t_522 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p52_B0_t_516 p52_B0_t_521

private theorem p52_B0_ok_522 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_522 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_516 p52_B0_ok_521

private def p52_B0_t_523 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p52_B0_ok_523 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_523 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_524 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))

private theorem p52_B0_ok_524 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_524 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_525 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p52_B0_ok_525 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_525 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_526 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p52_B0_t_524 p52_B0_t_525

private theorem p52_B0_ok_526 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_526 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_524 p52_B0_ok_525

private def p52_B0_t_527 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p52_B0_t_523 p52_B0_t_526

private theorem p52_B0_ok_527 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_527 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_523 p52_B0_ok_526

private def p52_B0_t_528 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p52_B0_t_522 p52_B0_t_527

private theorem p52_B0_ok_528 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_528 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_522 p52_B0_ok_527

private def p52_B0_t_529 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p52_B0_t_515 p52_B0_t_528

private theorem p52_B0_ok_529 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_529 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_515 p52_B0_ok_528

private def p52_B0_t_530 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p52_B0_t_514 p52_B0_t_529

private theorem p52_B0_ok_530 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_530 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_514 p52_B0_ok_529

private def p52_B0_t_531 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p52_B0_t_513 p52_B0_t_530

private theorem p52_B0_ok_531 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_531 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_513 p52_B0_ok_530

private def p52_B0_t_532 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p52_B0_t_512 p52_B0_t_531

private theorem p52_B0_ok_532 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_532 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_512 p52_B0_ok_531

private def p52_B0_t_533 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_533 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_533 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_534 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)))

private theorem p52_B0_ok_534 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_534 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_535 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) .leafEmpty)) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty)) .leafEmpty)))

private theorem p52_B0_ok_535 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_535 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_536 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p52_B0_t_534 p52_B0_t_535

private theorem p52_B0_ok_536 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_536 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_534 p52_B0_ok_535

private def p52_B0_t_537 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_537 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_537 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_538 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p52_B0_t_536 p52_B0_t_537

private theorem p52_B0_ok_538 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_538 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_536 p52_B0_ok_537

private def p52_B0_t_539 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p52_B0_t_533 p52_B0_t_538

private theorem p52_B0_ok_539 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_539 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_533 p52_B0_ok_538

private def p52_B0_t_540 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p52_B0_t_532 p52_B0_t_539

private theorem p52_B0_ok_540 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_540 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_532 p52_B0_ok_539

private def p52_B0_t_541 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_541 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_541 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_542 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p52_B0_ok_542 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_542 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_543 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty))

private theorem p52_B0_ok_543 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_543 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_544 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_544 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_544 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_545 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))))))

private theorem p52_B0_ok_545 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_545 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_546 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem p52_B0_ok_546 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_546 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_547 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p52_B0_t_545 p52_B0_t_546

private theorem p52_B0_ok_547 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_547 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_545 p52_B0_ok_546

private def p52_B0_t_548 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p52_B0_t_544 p52_B0_t_547

private theorem p52_B0_ok_548 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_548 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_544 p52_B0_ok_547

private def p52_B0_t_549 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p52_B0_t_543 p52_B0_t_548

private theorem p52_B0_ok_549 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_549 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_543 p52_B0_ok_548

private def p52_B0_t_550 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_550 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_550 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_551 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p52_B0_t_549 p52_B0_t_550

private theorem p52_B0_ok_551 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_551 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_549 p52_B0_ok_550

private def p52_B0_t_552 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p52_B0_t_542 p52_B0_t_551

private theorem p52_B0_ok_552 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_552 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_542 p52_B0_ok_551

private def p52_B0_t_553 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p52_B0_t_541 p52_B0_t_552

private theorem p52_B0_ok_553 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_553 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_541 p52_B0_ok_552

private def p52_B0_t_554 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_554 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_554 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_555 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p52_B0_t_553 p52_B0_t_554

private theorem p52_B0_ok_555 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_555 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_553 p52_B0_ok_554

private def p52_B0_t_556 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))))))) .leafEmpty)

private theorem p52_B0_ok_556 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_556 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_557 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))))))

private theorem p52_B0_ok_557 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_557 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_558 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)))))

private theorem p52_B0_ok_558 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p52_B0_t_558 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_559 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))))

private theorem p52_B0_ok_559 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p52_B0_t_559 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_560 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p52_B0_t_558 p52_B0_t_559

private theorem p52_B0_ok_560 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_560 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_558 p52_B0_ok_559

private def p52_B0_t_561 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p52_B0_t_557 p52_B0_t_560

private theorem p52_B0_ok_561 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_561 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_557 p52_B0_ok_560

private def p52_B0_t_562 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty))) .leafEmpty))))

private theorem p52_B0_ok_562 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_562 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_563 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p52_B0_t_561 p52_B0_t_562

private theorem p52_B0_ok_563 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_563 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_561 p52_B0_ok_562

private def p52_B0_t_564 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p52_B0_t_556 p52_B0_t_563

private theorem p52_B0_ok_564 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_564 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_556 p52_B0_ok_563

private def p52_B0_t_565 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p52_B0_ok_565 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_565 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_566 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)))))) .leafEmpty)

private theorem p52_B0_ok_566 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_566 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_567 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))))

private theorem p52_B0_ok_567 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_567 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_568 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty))))))

private theorem p52_B0_ok_568 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_568 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_569 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p52_B0_t_567 p52_B0_t_568

private theorem p52_B0_ok_569 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_569 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_567 p52_B0_ok_568

private def p52_B0_t_570 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p52_B0_t_566 p52_B0_t_569

private theorem p52_B0_ok_570 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_570 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_566 p52_B0_ok_569

private def p52_B0_t_571 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p52_B0_t_565 p52_B0_t_570

private theorem p52_B0_ok_571 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_571 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_565 p52_B0_ok_570

private def p52_B0_t_572 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p52_B0_t_564 p52_B0_t_571

private theorem p52_B0_ok_572 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p52_B0_t_572 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_564 p52_B0_ok_571

private def p52_B0_t_573 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p52_B0_ok_573 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_573 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_574 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p52_B0_ok_574 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_574 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_575 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p52_B0_t_573 p52_B0_t_574

private theorem p52_B0_ok_575 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_575 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_573 p52_B0_ok_574

private def p52_B0_t_576 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_576 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_576 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_577 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p52_B0_t_575 p52_B0_t_576

private theorem p52_B0_ok_577 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_577 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_575 p52_B0_ok_576

private def p52_B0_t_578 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p52_B0_ok_578 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_578 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_579 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafOk))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 87, 176⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p52_B0_ok_579 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_579 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_580 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p52_B0_t_578 p52_B0_t_579

private theorem p52_B0_ok_580 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_580 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_578 p52_B0_ok_579

private def p52_B0_t_581 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_581 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_581 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_582 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p52_B0_t_580 p52_B0_t_581

private theorem p52_B0_ok_582 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_582 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_580 p52_B0_ok_581

private def p52_B0_t_583 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p52_B0_t_577 p52_B0_t_582

private theorem p52_B0_ok_583 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_583 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_577 p52_B0_ok_582

private def p52_B0_t_584 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafOk .leafEmpty))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty))

private theorem p52_B0_ok_584 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_584 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_585 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p52_B0_t_583 p52_B0_t_584

private theorem p52_B0_ok_585 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p52_B0_t_585 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_583 p52_B0_ok_584

private def p52_B0_t_586 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p52_B0_t_572 p52_B0_t_585

private theorem p52_B0_ok_586 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_586 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_572 p52_B0_ok_585

private def p52_B0_t_587 : FiniteInitTree4 :=
  .leafEmpty

private theorem p52_B0_ok_587 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_587 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_588 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p52_B0_t_586 p52_B0_t_587

private theorem p52_B0_ok_588 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_588 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_586 p52_B0_ok_587

private def p52_B0_t_589 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafOk .leafEmpty)) .leafEmpty)))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)

private theorem p52_B0_ok_589 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_589 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_590 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p52_B0_t_588 p52_B0_t_589

private theorem p52_B0_ok_590 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_590 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_588 p52_B0_ok_589

private def p52_B0_t_591 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p52_B0_t_555 p52_B0_t_590

private theorem p52_B0_ok_591 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_591 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_555 p52_B0_ok_590

private def p52_B0_t_592 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p52_B0_t_540 p52_B0_t_591

private theorem p52_B0_ok_592 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 rootBox1011_B0 p52_B0_t_592 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_540 p52_B0_ok_591

def entry_B0_52 : DirectPanelEntry1011 :=
  ⟨⟨13, 25⟩, ⟨53, 100⟩, .panel 8 4 exp_B0_52 (some 76) (some 68) false p52_B0_t_592⟩

theorem entry_B0_52_bounds : entry_B0_52.pL = ⟨13, 25⟩ ∧ entry_B0_52.pU = ⟨53, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_52_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_52 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p52_B0_ok_592 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

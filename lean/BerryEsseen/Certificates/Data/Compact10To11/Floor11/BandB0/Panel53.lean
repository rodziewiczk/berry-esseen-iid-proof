module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_53 : SInt := ⟨false, 611048397441628897⟩
private def pu_B0_53 : SInt := ⟨false, 622577612487697368⟩
private def mu_B0_53 : SInt := ⟨false, 575422187398107326⟩

@[expose] def exp_B0_53 : DirectPanelExports1011 :=
  { dBoxHi := ⟨345287, 500000⟩, alInit := ⟨1777087, 2000000⟩, blInit := ⟨8994391, 10000000⟩, mlInit := ⟨569463, 1250000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 277, 2500⟩,
    hMinusOut := ⟨774829, 1000000⟩, hPlusOut := ⟨420511, 625000⟩,
    boxQuads := [
      { a := ⟨false, 4740473, 10000000⟩, fPlus := ⟨false, 571837, 2000000⟩, fMinus := ⟨false, 2875829, 10000000⟩, qBudget := ⟨5674281, 10000000⟩ },
      { a := ⟨false, 4740679, 10000000⟩, fPlus := ⟨false, 1429649, 5000000⟩, fMinus := ⟨false, 179751, 625000⟩, qBudget := ⟨5674681, 10000000⟩ },
      { a := ⟨false, 1851697, 5000000⟩, fPlus := ⟨false, 2869863, 10000000⟩, fMinus := ⟨false, 364787, 1250000⟩, qBudget := ⟨5720703, 10000000⟩ }
    ] }

private def p53_B0_t_593 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p53_B0_ok_593 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_593 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_594 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p53_B0_ok_594 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_594 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_595 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))))))

private theorem p53_B0_ok_595 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_595 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_596 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p53_B0_ok_596 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_596 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_597 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem p53_B0_ok_597 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_597 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_598 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))))

private theorem p53_B0_ok_598 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_598 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_599 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_599 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_599 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_600 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_598 p53_B0_t_599

private theorem p53_B0_ok_600 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_600 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_598 p53_B0_ok_599

private def p53_B0_t_601 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))))

private theorem p53_B0_ok_601 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_601 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_602 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_602 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_602 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_603 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_601 p53_B0_t_602

private theorem p53_B0_ok_603 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_603 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_601 p53_B0_ok_602

private def p53_B0_t_604 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p53_B0_t_600 p53_B0_t_603

private theorem p53_B0_ok_604 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_604 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_600 p53_B0_ok_603

private def p53_B0_t_605 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_597 p53_B0_t_604

private theorem p53_B0_ok_605 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_605 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_597 p53_B0_ok_604

private def p53_B0_t_606 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ .leafEmpty .leafEmpty))

private theorem p53_B0_ok_606 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_606 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_607 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))

private theorem p53_B0_ok_607 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_607 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_608 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p53_B0_ok_608 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_608 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_609 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))))

private theorem p53_B0_ok_609 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_609 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_610 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_608 p53_B0_t_609

private theorem p53_B0_ok_610 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_610 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_608 p53_B0_ok_609

private def p53_B0_t_611 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p53_B0_t_607 p53_B0_t_610

private theorem p53_B0_ok_611 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_611 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_607 p53_B0_ok_610

private def p53_B0_t_612 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_606 p53_B0_t_611

private theorem p53_B0_ok_612 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_612 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_606 p53_B0_ok_611

private def p53_B0_t_613 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_605 p53_B0_t_612

private theorem p53_B0_ok_613 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_613 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_605 p53_B0_ok_612

private def p53_B0_t_614 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p53_B0_t_596 p53_B0_t_613

private theorem p53_B0_ok_614 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_614 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_596 p53_B0_ok_613

private def p53_B0_t_615 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_595 p53_B0_t_614

private theorem p53_B0_ok_615 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_615 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_595 p53_B0_ok_614

private def p53_B0_t_616 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p53_B0_t_594 p53_B0_t_615

private theorem p53_B0_ok_616 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_616 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_594 p53_B0_ok_615

private def p53_B0_t_617 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p53_B0_t_593 p53_B0_t_616

private theorem p53_B0_ok_617 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_617 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_593 p53_B0_ok_616

private def p53_B0_t_618 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_618 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_618 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_619 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)))

private theorem p53_B0_ok_619 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_619 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_620 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty)) .leafEmpty)))

private theorem p53_B0_ok_620 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_620 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_621 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_619 p53_B0_t_620

private theorem p53_B0_ok_621 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_621 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_619 p53_B0_ok_620

private def p53_B0_t_622 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_622 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_622 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_623 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p53_B0_t_621 p53_B0_t_622

private theorem p53_B0_ok_623 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_623 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_621 p53_B0_ok_622

private def p53_B0_t_624 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p53_B0_t_618 p53_B0_t_623

private theorem p53_B0_ok_624 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_624 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_618 p53_B0_ok_623

private def p53_B0_t_625 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_B0_t_617 p53_B0_t_624

private theorem p53_B0_ok_625 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_625 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_617 p53_B0_ok_624

private def p53_B0_t_626 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_626 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_626 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_627 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p53_B0_ok_627 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_627 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_628 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)))) .leafEmpty))

private theorem p53_B0_ok_628 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_628 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_629 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_629 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_629 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_630 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))

private theorem p53_B0_ok_630 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_630 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_631 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_631 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_631 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_632 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_630 p53_B0_t_631

private theorem p53_B0_ok_632 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_632 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_630 p53_B0_ok_631

private def p53_B0_t_633 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty))))

private theorem p53_B0_ok_633 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_633 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_634 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_632 p53_B0_t_633

private theorem p53_B0_ok_634 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_634 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_632 p53_B0_ok_633

private def p53_B0_t_635 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_629 p53_B0_t_634

private theorem p53_B0_ok_635 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_635 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_629 p53_B0_ok_634

private def p53_B0_t_636 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_628 p53_B0_t_635

private theorem p53_B0_ok_636 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_636 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_628 p53_B0_ok_635

private def p53_B0_t_637 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_637 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_637 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_638 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_636 p53_B0_t_637

private theorem p53_B0_ok_638 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_638 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_636 p53_B0_ok_637

private def p53_B0_t_639 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_627 p53_B0_t_638

private theorem p53_B0_ok_639 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_639 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_627 p53_B0_ok_638

private def p53_B0_t_640 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p53_B0_t_626 p53_B0_t_639

private theorem p53_B0_ok_640 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_640 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_626 p53_B0_ok_639

private def p53_B0_t_641 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_641 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_641 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_642 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p53_B0_t_640 p53_B0_t_641

private theorem p53_B0_ok_642 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_642 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_640 p53_B0_ok_641

private def p53_B0_t_643 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty)))))))) .leafEmpty)

private theorem p53_B0_ok_643 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_643 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_644 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty))))))

private theorem p53_B0_ok_644 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p53_B0_t_644 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_645 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p53_B0_ok_645 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_645 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_646 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p53_B0_t_644 p53_B0_t_645

private theorem p53_B0_ok_646 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_646 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_644 p53_B0_ok_645

private def p53_B0_t_647 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))))))

private theorem p53_B0_ok_647 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p53_B0_t_647 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_648 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)))))

private theorem p53_B0_ok_648 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_648 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_649 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)))))

private theorem p53_B0_ok_649 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_649 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_650 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ p53_B0_t_648 p53_B0_t_649

private theorem p53_B0_ok_650 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_650 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_648 p53_B0_ok_649

private def p53_B0_t_651 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p53_B0_t_647 p53_B0_t_650

private theorem p53_B0_ok_651 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_651 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_647 p53_B0_ok_650

private def p53_B0_t_652 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_646 p53_B0_t_651

private theorem p53_B0_ok_652 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_652 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_646 p53_B0_ok_651

private def p53_B0_t_653 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty))))

private theorem p53_B0_ok_653 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_653 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_654 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_652 p53_B0_t_653

private theorem p53_B0_ok_654 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_654 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_652 p53_B0_ok_653

private def p53_B0_t_655 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_643 p53_B0_t_654

private theorem p53_B0_ok_655 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_655 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_643 p53_B0_ok_654

private def p53_B0_t_656 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p53_B0_ok_656 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_656 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_657 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))))))) .leafEmpty)

private theorem p53_B0_ok_657 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_657 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_658 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)))

private theorem p53_B0_ok_658 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_658 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_659 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p53_B0_ok_659 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_659 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_660 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p53_B0_t_658 p53_B0_t_659

private theorem p53_B0_ok_660 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_660 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_658 p53_B0_ok_659

private def p53_B0_t_661 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_657 p53_B0_t_660

private theorem p53_B0_ok_661 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_661 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_657 p53_B0_ok_660

private def p53_B0_t_662 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_656 p53_B0_t_661

private theorem p53_B0_ok_662 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_662 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_656 p53_B0_ok_661

private def p53_B0_t_663 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_655 p53_B0_t_662

private theorem p53_B0_ok_663 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_663 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_655 p53_B0_ok_662

private def p53_B0_t_664 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty)) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_664 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_664 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_665 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_665 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_665 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_666 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_666 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_666 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_667 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_665 p53_B0_t_666

private theorem p53_B0_ok_667 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_667 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_665 p53_B0_ok_666

private def p53_B0_t_668 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_668 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_668 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_669 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_667 p53_B0_t_668

private theorem p53_B0_ok_669 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_669 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_667 p53_B0_ok_668

private def p53_B0_t_670 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_664 p53_B0_t_669

private theorem p53_B0_ok_670 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_670 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_664 p53_B0_ok_669

private def p53_B0_t_671 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) .leafEmpty))

private theorem p53_B0_ok_671 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_671 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_672 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_670 p53_B0_t_671

private theorem p53_B0_ok_672 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_672 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_670 p53_B0_ok_671

private def p53_B0_t_673 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_663 p53_B0_t_672

private theorem p53_B0_ok_673 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_673 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_663 p53_B0_ok_672

private def p53_B0_t_674 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_674 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_674 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_675 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p53_B0_t_673 p53_B0_t_674

private theorem p53_B0_ok_675 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_675 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_673 p53_B0_ok_674

private def p53_B0_t_676 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)

private theorem p53_B0_ok_676 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_676 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_677 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p53_B0_t_675 p53_B0_t_676

private theorem p53_B0_ok_677 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_677 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_675 p53_B0_ok_676

private def p53_B0_t_678 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_B0_t_642 p53_B0_t_677

private theorem p53_B0_ok_678 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_678 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_642 p53_B0_ok_677

private def p53_B0_t_679 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p53_B0_t_625 p53_B0_t_678

private theorem p53_B0_ok_679 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 rootBox1011_B0 p53_B0_t_679 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_625 p53_B0_ok_678

def entry_B0_53 : DirectPanelEntry1011 :=
  ⟨⟨53, 100⟩, ⟨27, 50⟩, .panel 8 4 exp_B0_53 (some 76) (some 68) false p53_B0_t_679⟩

theorem entry_B0_53_bounds : entry_B0_53.pL = ⟨53, 100⟩ ∧ entry_B0_53.pU = ⟨27, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_53_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_53 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p53_B0_ok_679 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

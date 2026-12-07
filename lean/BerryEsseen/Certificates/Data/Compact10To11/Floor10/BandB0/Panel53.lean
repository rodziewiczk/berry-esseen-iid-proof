module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_53 : SInt := ⟨false, 611048397441628897⟩
private def pu_B0_53 : SInt := ⟨false, 622577612487697368⟩
private def mu_B0_53 : SInt := ⟨false, 575422187398107326⟩

@[expose] def exp_B0_53 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7728891, 10000000⟩, alInit := ⟨2150049, 2500000⟩, blInit := ⟨8870521, 10000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 791429, 10000000⟩, bOutHi := ⟨false, 277, 2500⟩,
    hMinusOut := ⟨4205263, 5000000⟩, hPlusOut := ⟨7183271, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 4784367, 10000000⟩, fPlus := ⟨false, 2958357, 10000000⟩, fMinus := ⟨false, 3056253, 10000000⟩, qBudget := ⟨5602251, 10000000⟩ },
      { a := ⟨false, 4784573, 10000000⟩, fPlus := ⟨false, 369811, 1250000⟩, fMinus := ⟨false, 3056439, 10000000⟩, qBudget := ⟨5602651, 10000000⟩ },
      { a := ⟨false, 961509, 2500000⟩, fPlus := ⟨false, 1489149, 5000000⟩, fMinus := ⟨false, 3098719, 10000000⟩, qBudget := ⟨5638763, 10000000⟩ }
    ] }

private def p53_B0_t_311 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty)))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)))))

private theorem p53_B0_ok_311 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_311 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_312 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))

private theorem p53_B0_ok_312 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_312 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_313 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty .leafEmpty))))

private theorem p53_B0_ok_313 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_313 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_314 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))))))

private theorem p53_B0_ok_314 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_314 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_315 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p53_B0_t_313 p53_B0_t_314

private theorem p53_B0_ok_315 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_315 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_313 p53_B0_ok_314

private def p53_B0_t_316 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)))))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)))))

private theorem p53_B0_ok_316 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_316 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_317 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p53_B0_ok_317 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_317 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_318 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_316 p53_B0_t_317

private theorem p53_B0_ok_318 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_318 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_316 p53_B0_ok_317

private def p53_B0_t_319 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 3200000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty)

private theorem p53_B0_ok_319 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_319 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_320 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p53_B0_ok_320 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_320 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_321 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 81, 80⟩ (.split 3 ⟨false, 87, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_321 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_321 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_322 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_320 p53_B0_t_321

private theorem p53_B0_ok_322 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_322 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_320 p53_B0_ok_321

private def p53_B0_t_323 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))))

private theorem p53_B0_ok_323 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_323 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_324 : FiniteInitTree4 :=
  (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 81, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_324 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_324 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_325 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_323 p53_B0_t_324

private theorem p53_B0_ok_325 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_325 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_323 p53_B0_ok_324

private def p53_B0_t_326 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p53_B0_t_322 p53_B0_t_325

private theorem p53_B0_ok_326 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_326 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_322 p53_B0_ok_325

private def p53_B0_t_327 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_319 p53_B0_t_326

private theorem p53_B0_ok_327 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_327 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_319 p53_B0_ok_326

private def p53_B0_t_328 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p53_B0_ok_328 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_328 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_329 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem p53_B0_ok_329 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_329 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_330 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))

private theorem p53_B0_ok_330 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_330 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_331 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_331 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_331 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_332 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_330 p53_B0_t_331

private theorem p53_B0_ok_332 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_332 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_330 p53_B0_ok_331

private def p53_B0_t_333 : FiniteInitTree4 := .split 2 ⟨true, 263, 4000⟩ p53_B0_t_329 p53_B0_t_332

private theorem p53_B0_ok_333 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_333 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨true, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 4000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_329 p53_B0_ok_332

private def p53_B0_t_334 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_328 p53_B0_t_333

private theorem p53_B0_ok_334 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_334 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_328 p53_B0_ok_333

private def p53_B0_t_335 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_327 p53_B0_t_334

private theorem p53_B0_ok_335 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_335 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_327 p53_B0_ok_334

private def p53_B0_t_336 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p53_B0_t_318 p53_B0_t_335

private theorem p53_B0_ok_336 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_336 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_318 p53_B0_ok_335

private def p53_B0_t_337 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_315 p53_B0_t_336

private theorem p53_B0_ok_337 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_337 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_315 p53_B0_ok_336

private def p53_B0_t_338 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p53_B0_t_312 p53_B0_t_337

private theorem p53_B0_ok_338 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_338 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_312 p53_B0_ok_337

private def p53_B0_t_339 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p53_B0_t_311 p53_B0_t_338

private theorem p53_B0_ok_339 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_339 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_311 p53_B0_ok_338

private def p53_B0_t_340 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_340 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_340 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_341 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)))) .leafEmpty)))

private theorem p53_B0_ok_341 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_341 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_342 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)) .leafEmpty)) .leafEmpty)))

private theorem p53_B0_ok_342 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_342 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_343 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_341 p53_B0_t_342

private theorem p53_B0_ok_343 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_343 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_341 p53_B0_ok_342

private def p53_B0_t_344 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_344 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_344 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_345 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p53_B0_t_343 p53_B0_t_344

private theorem p53_B0_ok_345 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_345 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_343 p53_B0_ok_344

private def p53_B0_t_346 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p53_B0_t_340 p53_B0_t_345

private theorem p53_B0_ok_346 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_346 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_340 p53_B0_ok_345

private def p53_B0_t_347 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_B0_t_339 p53_B0_t_346

private theorem p53_B0_ok_347 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_347 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_339 p53_B0_ok_346

private def p53_B0_t_348 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_348 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_348 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_349 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))))) .leafEmpty))) .leafEmpty)

private theorem p53_B0_ok_349 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_349 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_350 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)))) .leafEmpty))

private theorem p53_B0_ok_350 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_350 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_351 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_351 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_351 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_352 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafOk))))))

private theorem p53_B0_ok_352 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ } p53_B0_t_352 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_353 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 759771, 16000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p53_B0_ok_353 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ } p53_B0_t_353 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_354 : FiniteInitTree4 := .split 3 ⟨false, 43, 88⟩ p53_B0_t_352 p53_B0_t_353

private theorem p53_B0_ok_354 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_354 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨43, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨43, 88⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_352 p53_B0_ok_353

private def p53_B0_t_355 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ .leafEmpty (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 87, 176⟩ (.split 1 ⟨true, 253257, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty))))

private theorem p53_B0_ok_355 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_355 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_356 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_354 p53_B0_t_355

private theorem p53_B0_ok_356 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_356 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_354 p53_B0_ok_355

private def p53_B0_t_357 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p53_B0_t_351 p53_B0_t_356

private theorem p53_B0_ok_357 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_357 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_351 p53_B0_ok_356

private def p53_B0_t_358 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_350 p53_B0_t_357

private theorem p53_B0_ok_358 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_358 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_350 p53_B0_ok_357

private def p53_B0_t_359 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_359 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_359 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_360 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_358 p53_B0_t_359

private theorem p53_B0_ok_360 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_360 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_358 p53_B0_ok_359

private def p53_B0_t_361 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_349 p53_B0_t_360

private theorem p53_B0_ok_361 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_361 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_349 p53_B0_ok_360

private def p53_B0_t_362 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p53_B0_t_348 p53_B0_t_361

private theorem p53_B0_ok_362 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_362 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_348 p53_B0_ok_361

private def p53_B0_t_363 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_363 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_363 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_364 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p53_B0_t_362 p53_B0_t_363

private theorem p53_B0_ok_364 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_364 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_362 p53_B0_ok_363

private def p53_B0_t_365 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty)))))))) .leafEmpty)

private theorem p53_B0_ok_365 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_365 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_366 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p53_B0_ok_366 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p53_B0_t_366 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_367 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)))))

private theorem p53_B0_ok_367 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_367 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_368 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)))))

private theorem p53_B0_ok_368 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_368 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_369 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ p53_B0_t_367 p53_B0_t_368

private theorem p53_B0_ok_369 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_369 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_367 p53_B0_ok_368

private def p53_B0_t_370 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p53_B0_t_366 p53_B0_t_369

private theorem p53_B0_ok_370 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_370 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_366 p53_B0_ok_369

private def p53_B0_t_371 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))))))

private theorem p53_B0_ok_371 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ } p53_B0_t_371 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_372 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)))))

private theorem p53_B0_ok_372 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_372 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_373 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk)))))

private theorem p53_B0_ok_373 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_373 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_374 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ p53_B0_t_372 p53_B0_t_373

private theorem p53_B0_ok_374 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ } p53_B0_t_374 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_372 p53_B0_ok_373

private def p53_B0_t_375 : FiniteInitTree4 := .split 3 ⟨false, 41, 88⟩ p53_B0_t_371 p53_B0_t_374

private theorem p53_B0_ok_375 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_375 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨41, 88⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨41, 88⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_371 p53_B0_ok_374

private def p53_B0_t_376 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_370 p53_B0_t_375

private theorem p53_B0_ok_376 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_376 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_370 p53_B0_ok_375

private def p53_B0_t_377 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty))))

private theorem p53_B0_ok_377 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_377 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_378 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_376 p53_B0_t_377

private theorem p53_B0_ok_378 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_378 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_376 p53_B0_ok_377

private def p53_B0_t_379 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_365 p53_B0_t_378

private theorem p53_B0_ok_379 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_379 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_365 p53_B0_ok_378

private def p53_B0_t_380 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p53_B0_ok_380 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_380 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_381 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 759771, 16000000⟩ .leafEmpty .leafOk))))))) .leafEmpty)

private theorem p53_B0_ok_381 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_381 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_382 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafOk)))) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)))

private theorem p53_B0_ok_382 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_382 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_383 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 81, 176⟩ .leafEmpty (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 81, 176⟩ (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 16000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 83, 176⟩ (.split 1 ⟨false, 253257, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p53_B0_ok_383 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_383 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_384 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p53_B0_t_382 p53_B0_t_383

private theorem p53_B0_ok_384 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_384 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_382 p53_B0_ok_383

private def p53_B0_t_385 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_381 p53_B0_t_384

private theorem p53_B0_ok_385 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_385 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_381 p53_B0_ok_384

private def p53_B0_t_386 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_380 p53_B0_t_385

private theorem p53_B0_ok_386 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_386 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_380 p53_B0_ok_385

private def p53_B0_t_387 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_379 p53_B0_t_386

private theorem p53_B0_ok_387 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p53_B0_t_387 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_379 p53_B0_ok_386

private def p53_B0_t_388 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 83, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty)) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_388 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_388 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_389 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_389 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_389 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_390 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 85, 176⟩ (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) .leafEmpty)

private theorem p53_B0_ok_390 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_390 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_391 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p53_B0_t_389 p53_B0_t_390

private theorem p53_B0_ok_391 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_391 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_389 p53_B0_ok_390

private def p53_B0_t_392 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_392 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_392 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_393 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p53_B0_t_391 p53_B0_t_392

private theorem p53_B0_ok_393 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_393 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_391 p53_B0_ok_392

private def p53_B0_t_394 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p53_B0_t_388 p53_B0_t_393

private theorem p53_B0_ok_394 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_394 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_388 p53_B0_ok_393

private def p53_B0_t_395 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) .leafEmpty))

private theorem p53_B0_ok_395 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_395 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_396 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p53_B0_t_394 p53_B0_t_395

private theorem p53_B0_ok_396 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p53_B0_t_396 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_394 p53_B0_ok_395

private def p53_B0_t_397 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p53_B0_t_387 p53_B0_t_396

private theorem p53_B0_ok_397 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_397 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_387 p53_B0_ok_396

private def p53_B0_t_398 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_B0_ok_398 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_398 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_399 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p53_B0_t_397 p53_B0_t_398

private theorem p53_B0_ok_399 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_399 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_397 p53_B0_ok_398

private def p53_B0_t_400 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)

private theorem p53_B0_ok_400 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_400 = true := by
  prawitz_kernel_rfl

private def p53_B0_t_401 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p53_B0_t_399 p53_B0_t_400

private theorem p53_B0_ok_401 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_401 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_399 p53_B0_ok_400

private def p53_B0_t_402 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_B0_t_364 p53_B0_t_401

private theorem p53_B0_ok_402 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p53_B0_t_402 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_364 p53_B0_ok_401

private def p53_B0_t_403 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p53_B0_t_347 p53_B0_t_402

private theorem p53_B0_ok_403 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_53 pu_B0_53 mu_B0_53 c0_B0 cap_B0 exp_B0_53 rootBox1011_B0 p53_B0_t_403 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_B0_ok_347 p53_B0_ok_402

def entry_B0_53 : DirectPanelEntry1011 :=
  ⟨⟨53, 100⟩, ⟨27, 50⟩, .panel 8 4 exp_B0_53 (some 76) (some 68) false p53_B0_t_403⟩

theorem entry_B0_53_bounds : entry_B0_53.pL = ⟨53, 100⟩ ∧ entry_B0_53.pU = ⟨27, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_53_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_53 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p53_B0_ok_403 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_48 : SInt := ⟨false, 553402322211286548⟩
private def pu_B0_48 : SInt := ⟨false, 564931537257355019⟩
private def mu_B0_48 : SInt := ⟨false, 576345448621441339⟩

@[expose] def exp_B0_48 : DirectPanelExports1011 :=
  { dBoxHi := ⟨10488973, 10000000⟩, alInit := ⟨3208909, 5000000⟩, blInit := ⟨1114059, 1250000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 474857, 2500000⟩,
    hMinusOut := ⟨6397801, 5000000⟩, hPlusOut := ⟨10521297, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 6175967, 10000000⟩, fPlus := ⟨false, 3324493, 10000000⟩, fMinus := ⟨false, 4661877, 10000000⟩, qBudget := ⟨5727977, 10000000⟩ },
      { a := ⟨false, 3088151, 5000000⟩, fPlus := ⟨false, 16623, 50000⟩, fMinus := ⟨false, 2331087, 5000000⟩, qBudget := ⟨5728377, 10000000⟩ },
      { a := ⟨false, 5266941, 10000000⟩, fPlus := ⟨false, 167433, 500000⟩, fMinus := ⟨false, 4729557, 10000000⟩, qBudget := ⟨5818977, 10000000⟩ }
    ] }

private def p48_B0_t_162 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)))))

private theorem p48_B0_ok_162 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_162 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_163 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_163 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_163 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_164 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))))))))

private theorem p48_B0_ok_164 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_164 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_165 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))))

private theorem p48_B0_ok_165 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_165 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_166 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))))

private theorem p48_B0_ok_166 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_166 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_167 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)

private theorem p48_B0_ok_167 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_167 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_168 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))))

private theorem p48_B0_ok_168 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_168 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_169 : FiniteInitTree4 := .split 1 ⟨true, 253257, 4000000⟩ p48_B0_t_167 p48_B0_t_168

private theorem p48_B0_ok_169 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_169 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨true, 253257, 4000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_167 p48_B0_ok_168

private def p48_B0_t_170 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_166 p48_B0_t_169

private theorem p48_B0_ok_170 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_170 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_166 p48_B0_ok_169

private def p48_B0_t_171 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p48_B0_t_165 p48_B0_t_170

private theorem p48_B0_ok_171 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_171 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_165 p48_B0_ok_170

private def p48_B0_t_172 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_164 p48_B0_t_171

private theorem p48_B0_ok_172 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_172 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_164 p48_B0_ok_171

private def p48_B0_t_173 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p48_B0_t_163 p48_B0_t_172

private theorem p48_B0_ok_173 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_173 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_163 p48_B0_ok_172

private def p48_B0_t_174 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p48_B0_t_162 p48_B0_t_173

private theorem p48_B0_ok_174 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_174 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_162 p48_B0_ok_173

private def p48_B0_t_175 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_175 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_175 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_176 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty)))

private theorem p48_B0_ok_176 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_176 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_177 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafOk (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem p48_B0_ok_177 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_177 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_178 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_176 p48_B0_t_177

private theorem p48_B0_ok_178 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_178 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_176 p48_B0_ok_177

private def p48_B0_t_179 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_179 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_179 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_180 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_178 p48_B0_t_179

private theorem p48_B0_ok_180 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_180 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_178 p48_B0_ok_179

private def p48_B0_t_181 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p48_B0_t_175 p48_B0_t_180

private theorem p48_B0_ok_181 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_181 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_175 p48_B0_ok_180

private def p48_B0_t_182 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p48_B0_t_174 p48_B0_t_181

private theorem p48_B0_ok_182 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_182 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_174 p48_B0_ok_181

private def p48_B0_t_183 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_183 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_183 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_184 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_184 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_184 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_185 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_185 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_185 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_186 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_184 p48_B0_t_185

private theorem p48_B0_ok_186 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_186 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_184 p48_B0_ok_185

private def p48_B0_t_187 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p48_B0_t_183 p48_B0_t_186

private theorem p48_B0_ok_187 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_187 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_183 p48_B0_ok_186

private def p48_B0_t_188 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_188 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_188 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_189 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p48_B0_t_187 p48_B0_t_188

private theorem p48_B0_ok_189 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_189 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_187 p48_B0_ok_188

private def p48_B0_t_190 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk))) .leafEmpty)

private theorem p48_B0_ok_190 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_190 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_191 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_191 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_191 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_192 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_192 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_192 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_193 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_191 p48_B0_t_192

private theorem p48_B0_ok_193 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_193 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_191 p48_B0_ok_192

private def p48_B0_t_194 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p48_B0_ok_194 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_194 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_195 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_193 p48_B0_t_194

private theorem p48_B0_ok_195 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_195 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_193 p48_B0_ok_194

private def p48_B0_t_196 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_190 p48_B0_t_195

private theorem p48_B0_ok_196 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_196 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_190 p48_B0_ok_195

private def p48_B0_t_197 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p48_B0_ok_197 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_197 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_198 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafOk)))) .leafEmpty)

private theorem p48_B0_ok_198 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_198 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_199 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))))

private theorem p48_B0_ok_199 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_199 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_200 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_198 p48_B0_t_199

private theorem p48_B0_ok_200 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_200 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_198 p48_B0_ok_199

private def p48_B0_t_201 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_197 p48_B0_t_200

private theorem p48_B0_ok_201 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_201 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_197 p48_B0_ok_200

private def p48_B0_t_202 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p48_B0_t_196 p48_B0_t_201

private theorem p48_B0_ok_202 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_202 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_196 p48_B0_ok_201

private def p48_B0_t_203 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_203 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_203 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_204 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ .leafOk .leafOk)) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_204 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_204 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_205 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_203 p48_B0_t_204

private theorem p48_B0_ok_205 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_205 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_203 p48_B0_ok_204

private def p48_B0_t_206 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p48_B0_ok_206 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_206 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_207 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_205 p48_B0_t_206

private theorem p48_B0_ok_207 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_207 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_205 p48_B0_ok_206

private def p48_B0_t_208 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafOk .leafOk) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafOk .leafOk) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_208 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_208 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_209 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 789, 8000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafOk))))

private theorem p48_B0_ok_209 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_209 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_210 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_208 p48_B0_t_209

private theorem p48_B0_ok_210 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_210 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_208 p48_B0_ok_209

private def p48_B0_t_211 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p48_B0_ok_211 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_211 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_212 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_210 p48_B0_t_211

private theorem p48_B0_ok_212 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_212 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_210 p48_B0_ok_211

private def p48_B0_t_213 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_207 p48_B0_t_212

private theorem p48_B0_ok_213 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_213 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_207 p48_B0_ok_212

private def p48_B0_t_214 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)))))

private theorem p48_B0_ok_214 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_214 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_215 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk (.split 2 ⟨false, 263, 1600⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))))

private theorem p48_B0_ok_215 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_215 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_216 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))

private theorem p48_B0_ok_216 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_216 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_217 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))

private theorem p48_B0_ok_217 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_217 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_218 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p48_B0_t_216 p48_B0_t_217

private theorem p48_B0_ok_218 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_218 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_216 p48_B0_ok_217

private def p48_B0_t_219 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_215 p48_B0_t_218

private theorem p48_B0_ok_219 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_219 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_215 p48_B0_ok_218

private def p48_B0_t_220 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_214 p48_B0_t_219

private theorem p48_B0_ok_220 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_220 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_214 p48_B0_ok_219

private def p48_B0_t_221 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p48_B0_t_213 p48_B0_t_220

private theorem p48_B0_ok_221 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_221 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_213 p48_B0_ok_220

private def p48_B0_t_222 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_202 p48_B0_t_221

private theorem p48_B0_ok_222 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_222 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_202 p48_B0_ok_221

private def p48_B0_t_223 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_223 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_223 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_224 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_222 p48_B0_t_223

private theorem p48_B0_ok_224 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_224 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_222 p48_B0_ok_223

private def p48_B0_t_225 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty))) .leafEmpty))

private theorem p48_B0_ok_225 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_225 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_226 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))))) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_226 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_226 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_227 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_225 p48_B0_t_226

private theorem p48_B0_ok_227 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_227 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_225 p48_B0_ok_226

private def p48_B0_t_228 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p48_B0_t_224 p48_B0_t_227

private theorem p48_B0_ok_228 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_228 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_224 p48_B0_ok_227

private def p48_B0_t_229 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p48_B0_t_189 p48_B0_t_228

private theorem p48_B0_ok_229 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_229 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_189 p48_B0_ok_228

private def p48_B0_t_230 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p48_B0_t_182 p48_B0_t_229

private theorem p48_B0_ok_230 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 rootBox1011_B0 p48_B0_t_230 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_182 p48_B0_ok_229

def entry_B0_48 : DirectPanelEntry1011 :=
  ⟨⟨12, 25⟩, ⟨49, 100⟩, .panel 8 4 exp_B0_48 (some 72) (some 76) false p48_B0_t_230⟩

theorem entry_B0_48_bounds : entry_B0_48.pL = ⟨12, 25⟩ ∧ entry_B0_48.pU = ⟨49, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_48_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_48 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p48_B0_ok_230 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

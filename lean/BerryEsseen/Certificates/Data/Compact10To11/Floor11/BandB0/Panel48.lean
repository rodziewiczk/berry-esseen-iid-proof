module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_48 : SInt := ⟨false, 553402322211286548⟩
private def pu_B0_48 : SInt := ⟨false, 564931537257355019⟩
private def mu_B0_48 : SInt := ⟨false, 576345448621441339⟩

@[expose] def exp_B0_48 : DirectPanelExports1011 :=
  { dBoxHi := ⟨9373807, 10000000⟩, alInit := ⟨211589, 312500⟩, blInit := ⟨1816903, 2000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 79143, 2500000⟩, bOutHi := ⟨false, 474857, 2500000⟩,
    hMinusOut := ⟨12320799, 10000000⟩, hPlusOut := ⟨9474329, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 613913, 1000000⟩, fPlus := ⟨false, 629819, 2000000⟩, fMinus := ⟨false, 2227203, 5000000⟩, qBudget := ⟨2879341, 5000000⟩ },
      { a := ⟨false, 3069733, 5000000⟩, fPlus := ⟨false, 787311, 2500000⟩, fMinus := ⟨false, 4454703, 10000000⟩, qBudget := ⟨2879541, 5000000⟩ },
      { a := ⟨false, 641447, 1250000⟩, fPlus := ⟨false, 3176293, 10000000⟩, fMinus := ⟨false, 2261043, 5000000⟩, qBudget := ⟨2924841, 5000000⟩ }
    ] }

private def p48_B0_t_262 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))))

private theorem p48_B0_ok_262 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_262 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_263 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_263 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_263 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_264 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) .leafEmpty))))))

private theorem p48_B0_ok_264 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_264 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_265 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p48_B0_ok_265 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_265 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_266 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafEmpty)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))))

private theorem p48_B0_ok_266 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_266 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_267 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)))))))

private theorem p48_B0_ok_267 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_267 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_268 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_266 p48_B0_t_267

private theorem p48_B0_ok_268 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_268 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_266 p48_B0_ok_267

private def p48_B0_t_269 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p48_B0_t_265 p48_B0_t_268

private theorem p48_B0_ok_269 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_269 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_265 p48_B0_ok_268

private def p48_B0_t_270 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_264 p48_B0_t_269

private theorem p48_B0_ok_270 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_270 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_264 p48_B0_ok_269

private def p48_B0_t_271 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p48_B0_t_263 p48_B0_t_270

private theorem p48_B0_ok_271 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_271 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_263 p48_B0_ok_270

private def p48_B0_t_272 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p48_B0_t_262 p48_B0_t_271

private theorem p48_B0_ok_272 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_272 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_262 p48_B0_ok_271

private def p48_B0_t_273 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_273 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_273 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_274 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)))

private theorem p48_B0_ok_274 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_274 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_275 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafOk (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafOk (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty)))) .leafEmpty)))

private theorem p48_B0_ok_275 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_275 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_276 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_274 p48_B0_t_275

private theorem p48_B0_ok_276 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_276 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_274 p48_B0_ok_275

private def p48_B0_t_277 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_277 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_277 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_278 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_276 p48_B0_t_277

private theorem p48_B0_ok_278 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_278 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_276 p48_B0_ok_277

private def p48_B0_t_279 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p48_B0_t_273 p48_B0_t_278

private theorem p48_B0_ok_279 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_279 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_273 p48_B0_ok_278

private def p48_B0_t_280 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p48_B0_t_272 p48_B0_t_279

private theorem p48_B0_ok_280 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_280 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_272 p48_B0_ok_279

private def p48_B0_t_281 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_281 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_281 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_282 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_282 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_282 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_283 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_283 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_283 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_284 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_282 p48_B0_t_283

private theorem p48_B0_ok_284 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_284 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_282 p48_B0_ok_283

private def p48_B0_t_285 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p48_B0_t_281 p48_B0_t_284

private theorem p48_B0_ok_285 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_285 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_281 p48_B0_ok_284

private def p48_B0_t_286 : FiniteInitTree4 :=
  .leafEmpty

private theorem p48_B0_ok_286 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_286 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_287 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p48_B0_t_285 p48_B0_t_286

private theorem p48_B0_ok_287 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_287 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_285 p48_B0_ok_286

private def p48_B0_t_288 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafOk) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk))))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafOk (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p48_B0_ok_288 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_288 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_289 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_289 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_289 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_290 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_290 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_290 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_291 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_289 p48_B0_t_290

private theorem p48_B0_ok_291 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_291 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_289 p48_B0_ok_290

private def p48_B0_t_292 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p48_B0_ok_292 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_292 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_293 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_291 p48_B0_t_292

private theorem p48_B0_ok_293 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_293 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_291 p48_B0_ok_292

private def p48_B0_t_294 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_288 p48_B0_t_293

private theorem p48_B0_ok_294 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_294 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_288 p48_B0_ok_293

private def p48_B0_t_295 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p48_B0_ok_295 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_295 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_296 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) .leafEmpty)

private theorem p48_B0_ok_296 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_296 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_297 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))))

private theorem p48_B0_ok_297 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_297 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_298 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_296 p48_B0_t_297

private theorem p48_B0_ok_298 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_298 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_296 p48_B0_ok_297

private def p48_B0_t_299 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_295 p48_B0_t_298

private theorem p48_B0_ok_299 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_299 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_295 p48_B0_ok_298

private def p48_B0_t_300 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p48_B0_t_294 p48_B0_t_299

private theorem p48_B0_ok_300 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p48_B0_t_300 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_294 p48_B0_ok_299

private def p48_B0_t_301 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_301 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_301 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_302 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_302 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_302 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_303 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_301 p48_B0_t_302

private theorem p48_B0_ok_303 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_303 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_301 p48_B0_ok_302

private def p48_B0_t_304 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p48_B0_ok_304 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_304 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_305 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_303 p48_B0_t_304

private theorem p48_B0_ok_305 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_305 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_303 p48_B0_ok_304

private def p48_B0_t_306 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_306 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_306 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_307 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p48_B0_ok_307 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_307 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_308 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p48_B0_t_306 p48_B0_t_307

private theorem p48_B0_ok_308 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_308 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_306 p48_B0_ok_307

private def p48_B0_t_309 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p48_B0_ok_309 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_309 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_310 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_308 p48_B0_t_309

private theorem p48_B0_ok_310 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_310 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_308 p48_B0_ok_309

private def p48_B0_t_311 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_305 p48_B0_t_310

private theorem p48_B0_ok_311 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_311 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_305 p48_B0_ok_310

private def p48_B0_t_312 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)))))

private theorem p48_B0_ok_312 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_312 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_313 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty)))))

private theorem p48_B0_ok_313 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_313 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_314 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))

private theorem p48_B0_ok_314 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_314 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_315 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))

private theorem p48_B0_ok_315 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_315 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_316 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p48_B0_t_314 p48_B0_t_315

private theorem p48_B0_ok_316 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_316 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_314 p48_B0_ok_315

private def p48_B0_t_317 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p48_B0_t_313 p48_B0_t_316

private theorem p48_B0_ok_317 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_317 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_313 p48_B0_ok_316

private def p48_B0_t_318 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p48_B0_t_312 p48_B0_t_317

private theorem p48_B0_ok_318 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_318 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_312 p48_B0_ok_317

private def p48_B0_t_319 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p48_B0_t_311 p48_B0_t_318

private theorem p48_B0_ok_319 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p48_B0_t_319 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_311 p48_B0_ok_318

private def p48_B0_t_320 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p48_B0_t_300 p48_B0_t_319

private theorem p48_B0_ok_320 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_320 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_300 p48_B0_ok_319

private def p48_B0_t_321 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_321 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_321 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_322 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_320 p48_B0_t_321

private theorem p48_B0_ok_322 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_322 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_320 p48_B0_ok_321

private def p48_B0_t_323 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty))) .leafEmpty))

private theorem p48_B0_ok_323 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_323 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_324 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))))) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)

private theorem p48_B0_ok_324 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_324 = true := by
  prawitz_kernel_rfl

private def p48_B0_t_325 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p48_B0_t_323 p48_B0_t_324

private theorem p48_B0_ok_325 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_325 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_323 p48_B0_ok_324

private def p48_B0_t_326 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p48_B0_t_322 p48_B0_t_325

private theorem p48_B0_ok_326 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_326 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_322 p48_B0_ok_325

private def p48_B0_t_327 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p48_B0_t_287 p48_B0_t_326

private theorem p48_B0_ok_327 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p48_B0_t_327 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_287 p48_B0_ok_326

private def p48_B0_t_328 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p48_B0_t_280 p48_B0_t_327

private theorem p48_B0_ok_328 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_48 pu_B0_48 mu_B0_48 c0_B0 cap_B0 exp_B0_48 rootBox1011_B0 p48_B0_t_328 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_B0_ok_280 p48_B0_ok_327

def entry_B0_48 : DirectPanelEntry1011 :=
  ⟨⟨12, 25⟩, ⟨49, 100⟩, .panel 8 4 exp_B0_48 (some 72) (some 76) false p48_B0_t_328⟩

theorem entry_B0_48_bounds : entry_B0_48.pL = ⟨12, 25⟩ ∧ entry_B0_48.pU = ⟨49, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_48_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_48 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p48_B0_ok_328 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

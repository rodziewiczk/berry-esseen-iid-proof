module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_42 : SInt := ⟨false, 484227031934875729⟩
private def pu_BN_42 : SInt := ⟨false, 495756246980944200⟩
private def mu_BN_42 : SInt := ⟨false, 570783480635943845⟩

@[expose] def exp_BN_42 : DirectPanelExports1011 :=
  { dBoxHi := ⟨3851851, 2500000⟩, alInit := ⟨2037867, 5000000⟩, blInit := ⟨4263843, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 384027, 10000000⟩, bOutHi := ⟨false, 336023, 1250000⟩,
    hMinusOut := ⟨17407417, 10000000⟩, hPlusOut := ⟨13506597, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 41223, 40000⟩, fPlus := ⟨false, 27727, 31250⟩, fMinus := ⟨false, 51617, 50000⟩, qBudget := ⟨89047, 250000⟩ },
      { a := ⟨false, 16829, 15625⟩, fPlus := ⟨false, 27727, 31250⟩, fMinus := ⟨false, 51617, 50000⟩, qBudget := ⟨415711, 1000000⟩ },
      { a := ⟨false, 1030987, 1000000⟩, fPlus := ⟨false, 443691, 500000⟩, fMinus := ⟨false, 258177, 250000⟩, qBudget := ⟨89113, 250000⟩ },
      { a := ⟨false, 215499, 200000⟩, fPlus := ⟨false, 443691, 500000⟩, fMinus := ⟨false, 258177, 250000⟩, qBudget := ⟨415987, 1000000⟩ },
      { a := ⟨false, 980301, 1000000⟩, fPlus := ⟨false, 35603, 40000⟩, fMinus := ⟨false, 208219, 200000⟩, qBudget := ⟨181229, 500000⟩ },
      { a := ⟨false, 1024699, 1000000⟩, fPlus := ⟨false, 35603, 40000⟩, fMinus := ⟨false, 208219, 200000⟩, qBudget := ⟨211133, 500000⟩ }
    ] }

private def p42_BN_t_197 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p42_BN_ok_197 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_197 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_198 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p42_BN_ok_198 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_198 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_199 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk))))))

private theorem p42_BN_ok_199 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p42_BN_t_199 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_200 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))

private theorem p42_BN_ok_200 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p42_BN_t_200 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_201 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p42_BN_t_199 p42_BN_t_200

private theorem p42_BN_ok_201 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_201 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_199 p42_BN_ok_200

private def p42_BN_t_202 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem p42_BN_ok_202 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_202 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_203 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p42_BN_t_201 p42_BN_t_202

private theorem p42_BN_ok_203 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_203 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_201 p42_BN_ok_202

private def p42_BN_t_204 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafOk) .leafEmpty))

private theorem p42_BN_ok_204 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_204 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_205 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty))))))

private theorem p42_BN_ok_205 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p42_BN_t_205 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_206 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p42_BN_ok_206 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p42_BN_t_206 = true := by
  prawitz_kernel_rfl

private def p42_BN_t_207 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p42_BN_t_205 p42_BN_t_206

private theorem p42_BN_ok_207 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_207 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_205 p42_BN_ok_206

private def p42_BN_t_208 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p42_BN_t_204 p42_BN_t_207

private theorem p42_BN_ok_208 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_208 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_204 p42_BN_ok_207

private def p42_BN_t_209 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p42_BN_t_203 p42_BN_t_208

private theorem p42_BN_ok_209 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_209 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_203 p42_BN_ok_208

private def p42_BN_t_210 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p42_BN_t_198 p42_BN_t_209

private theorem p42_BN_ok_210 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p42_BN_t_210 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_198 p42_BN_ok_209

private def p42_BN_t_211 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p42_BN_t_197 p42_BN_t_210

private theorem p42_BN_ok_211 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_42 pu_BN_42 mu_BN_42 c0_BN cap_BN exp_BN_42 rootBox1011_BN p42_BN_t_211 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p42_BN_ok_197 p42_BN_ok_210

def entry_BN_42 : DirectPanelEntry1011 :=
  ⟨⟨21, 50⟩, ⟨43, 100⟩, .panel 8 4 exp_BN_42 (some 76) (some 92) false p42_BN_t_211⟩

theorem entry_BN_42_bounds : entry_BN_42.pL = ⟨21, 50⟩ ∧ entry_BN_42.pU = ⟨43, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_42_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_42 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p42_BN_ok_211 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

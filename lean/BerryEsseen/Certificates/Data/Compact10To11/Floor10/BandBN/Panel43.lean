module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_43 : SInt := ⟨false, 495756246980944199⟩
private def pu_BN_43 : SInt := ⟨false, 507285462027012670⟩
private def mu_BN_43 : SInt := ⟨false, 572295184464628597⟩

@[expose] def exp_BN_43 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2985351, 2000000⟩, alInit := ⟨4325051, 10000000⟩, blInit := ⟨4408943, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 0, 1⟩, bOutHi := ⟨false, 336023, 1250000⟩,
    hMinusOut := ⟨16651413, 10000000⟩, hPlusOut := ⟨3316881, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 484293, 500000⟩, fPlus := ⟨false, 24357, 31250⟩, fMinus := ⟨false, 902339, 1000000⟩, qBudget := ⟨46307, 125000⟩ },
      { a := ⟨false, 1013313, 1000000⟩, fPlus := ⟨false, 24357, 31250⟩, fMinus := ⟨false, 902339, 1000000⟩, qBudget := ⟨43007, 100000⟩ },
      { a := ⟨false, 242241, 250000⟩, fPlus := ⟨false, 779517, 1000000⟩, fMinus := ⟨false, 902643, 1000000⟩, qBudget := ⟨2317, 6250⟩ },
      { a := ⟨false, 1013717, 1000000⟩, fPlus := ⟨false, 779517, 1000000⟩, fMinus := ⟨false, 902643, 1000000⟩, qBudget := ⟨215173, 500000⟩ },
      { a := ⟨false, 183501, 200000⟩, fPlus := ⟨false, 195411, 250000⟩, fMinus := ⟨false, 909543, 1000000⟩, qBudget := ⟨188363, 500000⟩ },
      { a := ⟨false, 960123, 1000000⟩, fPlus := ⟨false, 195411, 250000⟩, fMinus := ⟨false, 909543, 1000000⟩, qBudget := ⟨3493, 8000⟩ }
    ] }

private def p43_BN_t_212 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p43_BN_ok_212 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_212 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_213 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p43_BN_ok_213 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_213 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_214 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk))))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk))))

private theorem p43_BN_ok_214 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p43_BN_t_214 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_215 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk)))) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 64⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk))))))

private theorem p43_BN_ok_215 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p43_BN_t_215 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_216 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p43_BN_t_214 p43_BN_t_215

private theorem p43_BN_ok_216 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p43_BN_t_216 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_214 p43_BN_ok_215

private def p43_BN_t_217 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafOk)))))

private theorem p43_BN_ok_217 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p43_BN_t_217 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_218 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p43_BN_t_216 p43_BN_t_217

private theorem p43_BN_ok_218 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_218 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_216 p43_BN_ok_217

private def p43_BN_t_219 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))) .leafEmpty)))

private theorem p43_BN_ok_219 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_219 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_220 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p43_BN_t_218 p43_BN_t_219

private theorem p43_BN_ok_220 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_220 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_218 p43_BN_ok_219

private def p43_BN_t_221 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk)))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk)) .leafEmpty))

private theorem p43_BN_ok_221 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_221 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_222 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk))))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty))))) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty))))))

private theorem p43_BN_ok_222 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p43_BN_t_222 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_223 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) .leafEmpty)))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))))

private theorem p43_BN_ok_223 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p43_BN_t_223 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_224 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p43_BN_ok_224 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p43_BN_t_224 = true := by
  prawitz_kernel_rfl

private def p43_BN_t_225 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p43_BN_t_223 p43_BN_t_224

private theorem p43_BN_ok_225 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p43_BN_t_225 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_223 p43_BN_ok_224

private def p43_BN_t_226 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p43_BN_t_222 p43_BN_t_225

private theorem p43_BN_ok_226 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_226 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_222 p43_BN_ok_225

private def p43_BN_t_227 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p43_BN_t_221 p43_BN_t_226

private theorem p43_BN_ok_227 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_227 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_221 p43_BN_ok_226

private def p43_BN_t_228 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p43_BN_t_220 p43_BN_t_227

private theorem p43_BN_ok_228 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_228 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_220 p43_BN_ok_227

private def p43_BN_t_229 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p43_BN_t_213 p43_BN_t_228

private theorem p43_BN_ok_229 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p43_BN_t_229 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_213 p43_BN_ok_228

private def p43_BN_t_230 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p43_BN_t_212 p43_BN_t_229

private theorem p43_BN_ok_230 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_43 pu_BN_43 mu_BN_43 c0_BN cap_BN exp_BN_43 rootBox1011_BN p43_BN_t_230 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p43_BN_ok_212 p43_BN_ok_229

def entry_BN_43 : DirectPanelEntry1011 :=
  ⟨⟨43, 100⟩, ⟨11, 25⟩, .panel 8 4 exp_BN_43 (some 72) (some 92) false p43_BN_t_230⟩

theorem entry_BN_43_bounds : entry_BN_43.pL = ⟨43, 100⟩ ∧ entry_BN_43.pU = ⟨11, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_43_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_43 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p43_BN_ok_230 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

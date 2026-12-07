module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_53 : SInt := ⟨false, 611048397441628897⟩
private def pu_BN_53 : SInt := ⟨false, 622577612487697368⟩
private def mu_BN_53 : SInt := ⟨false, 575422187398107326⟩

@[expose] def exp_BN_53 : DirectPanelExports1011 :=
  { dBoxHi := ⟨471389, 400000⟩, alInit := ⟨6995859, 10000000⟩, blInit := ⟨8663349, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 480033, 2500000⟩,
    hMinusOut := ⟨3120601, 2500000⟩, hPlusOut := ⟨5118389, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 681399, 1000000⟩, fPlus := ⟨false, 1179153, 2500000⟩, fMinus := ⟨false, 1040507, 2000000⟩, qBudget := ⟨5998881, 10000000⟩ },
      { a := ⟨false, 1703591, 2500000⟩, fPlus := ⟨false, 1179219, 2500000⟩, fMinus := ⟨false, 650361, 1250000⟩, qBudget := ⟨5999321, 10000000⟩ },
      { a := ⟨false, 156277, 250000⟩, fPlus := ⟨false, 2376397, 5000000⟩, fMinus := ⟨false, 1312767, 2500000⟩, qBudget := ⟨6059381, 10000000⟩ }
    ] }

private def p53_BN_t_348 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)))))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 89, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)))))))))

private theorem p53_BN_ok_348 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_348 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_349 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty))) .leafEmpty))

private theorem p53_BN_ok_349 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_349 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_350 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_BN_t_348 p53_BN_t_349

private theorem p53_BN_ok_350 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_350 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_348 p53_BN_ok_349

private def p53_BN_t_351 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk))))) .leafEmpty))) .leafEmpty)

private theorem p53_BN_ok_351 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_351 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_352 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty)))))

private theorem p53_BN_ok_352 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p53_BN_t_352 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_353 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafOk)))))

private theorem p53_BN_ok_353 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p53_BN_t_353 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_354 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p53_BN_t_352 p53_BN_t_353

private theorem p53_BN_ok_354 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p53_BN_t_354 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_352 p53_BN_ok_353

private def p53_BN_t_355 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty))

private theorem p53_BN_ok_355 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p53_BN_t_355 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_356 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p53_BN_t_354 p53_BN_t_355

private theorem p53_BN_ok_356 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_356 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_354 p53_BN_ok_355

private def p53_BN_t_357 : FiniteInitTree4 :=
  .leafEmpty

private theorem p53_BN_ok_357 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_357 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_358 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p53_BN_t_356 p53_BN_t_357

private theorem p53_BN_ok_358 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_358 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_356 p53_BN_ok_357

private def p53_BN_t_359 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))

private theorem p53_BN_ok_359 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_359 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_360 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p53_BN_t_358 p53_BN_t_359

private theorem p53_BN_ok_360 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_360 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_358 p53_BN_ok_359

private def p53_BN_t_361 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p53_BN_t_351 p53_BN_t_360

private theorem p53_BN_ok_361 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_361 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_351 p53_BN_ok_360

private def p53_BN_t_362 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p53_BN_t_350 p53_BN_t_361

private theorem p53_BN_ok_362 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 rootBox1011_BN p53_BN_t_362 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_350 p53_BN_ok_361

def entry_BN_53 : DirectPanelEntry1011 :=
  ⟨⟨53, 100⟩, ⟨27, 50⟩, .panel 8 4 exp_BN_53 (some 76) (some 72) false p53_BN_t_362⟩

theorem entry_BN_53_bounds : entry_BN_53.pL = ⟨53, 100⟩ ∧ entry_BN_53.pU = ⟨27, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_53_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_53 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p53_BN_ok_362 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

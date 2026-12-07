module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_54 : SInt := ⟨false, 622577612487697367⟩
private def pu_BN_54 : SInt := ⟨false, 634106827533765837⟩
private def mu_BN_54 : SInt := ⟨false, 574613116934318777⟩

@[expose] def exp_BN_54 : DirectPanelExports1011 :=
  { dBoxHi := ⟨9837181, 10000000⟩, alInit := ⟨1644467, 2000000⟩, blInit := ⟨1111573, 1250000⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 384027, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨9671677, 10000000⟩, hPlusOut := ⟨8540737, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 3027457, 5000000⟩, fPlus := ⟨false, 3906547, 10000000⟩, fMinus := ⟨false, 927199, 2500000⟩, qBudget := ⟨6260761, 10000000⟩ },
      { a := ⟨false, 6055219, 10000000⟩, fPlus := ⟨false, 976681, 2500000⟩, fMinus := ⟨false, 3709051, 10000000⟩, qBudget := ⟨6261201, 10000000⟩ },
      { a := ⟨false, 5475839, 10000000⟩, fPlus := ⟨false, 3930957, 10000000⟩, fMinus := ⟨false, 1871937, 5000000⟩, qBudget := ⟨6321261, 10000000⟩ }
    ] }

private def p54_BN_t_363 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)

private theorem p54_BN_ok_363 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨true, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_363 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_364 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p54_BN_ok_364 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_364 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_365 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))))))

private theorem p54_BN_ok_365 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_365 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_366 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty)))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 2 ⟨true, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty))))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))))))))

private theorem p54_BN_ok_366 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_366 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_367 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p54_BN_t_365 p54_BN_t_366

private theorem p54_BN_ok_367 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_367 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_365 p54_BN_ok_366

private def p54_BN_t_368 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ p54_BN_t_364 p54_BN_t_367

private theorem p54_BN_ok_368 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_368 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_364 p54_BN_ok_367

private def p54_BN_t_369 : FiniteInitTree4 := .split 2 ⟨true, 13, 40⟩ p54_BN_t_363 p54_BN_t_368

private theorem p54_BN_ok_369 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_369 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨true, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_363 p54_BN_ok_368

private def p54_BN_t_370 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty))) .leafEmpty))) .leafEmpty))

private theorem p54_BN_ok_370 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_370 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_371 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_BN_t_369 p54_BN_t_370

private theorem p54_BN_ok_371 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_371 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_369 p54_BN_ok_370

private def p54_BN_t_372 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_372 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_372 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_373 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty)) .leafEmpty)

private theorem p54_BN_ok_373 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_373 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_374 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_374 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_374 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_375 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk))))))

private theorem p54_BN_ok_375 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_375 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_376 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty))))

private theorem p54_BN_ok_376 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_376 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_377 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p54_BN_t_375 p54_BN_t_376

private theorem p54_BN_ok_377 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_377 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_375 p54_BN_ok_376

private def p54_BN_t_378 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ p54_BN_t_374 p54_BN_t_377

private theorem p54_BN_ok_378 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_378 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_374 p54_BN_ok_377

private def p54_BN_t_379 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_379 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_379 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_380 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p54_BN_t_378 p54_BN_t_379

private theorem p54_BN_ok_380 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_380 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_378 p54_BN_ok_379

private def p54_BN_t_381 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p54_BN_t_373 p54_BN_t_380

private theorem p54_BN_ok_381 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_381 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_373 p54_BN_ok_380

private def p54_BN_t_382 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ p54_BN_t_372 p54_BN_t_381

private theorem p54_BN_ok_382 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_382 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_372 p54_BN_ok_381

private def p54_BN_t_383 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_383 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_383 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_384 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p54_BN_t_382 p54_BN_t_383

private theorem p54_BN_ok_384 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_384 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_382 p54_BN_ok_383

private def p54_BN_t_385 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p54_BN_ok_385 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_385 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_386 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))))

private theorem p54_BN_ok_386 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_386 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_387 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))))

private theorem p54_BN_ok_387 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_387 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_388 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p54_BN_t_386 p54_BN_t_387

private theorem p54_BN_ok_388 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_388 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_386 p54_BN_ok_387

private def p54_BN_t_389 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p54_BN_t_385 p54_BN_t_388

private theorem p54_BN_ok_389 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_389 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_385 p54_BN_ok_388

private def p54_BN_t_390 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty))) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty))) .leafEmpty))))

private theorem p54_BN_ok_390 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_390 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_391 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p54_BN_t_389 p54_BN_t_390

private theorem p54_BN_ok_391 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_391 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_389 p54_BN_ok_390

private def p54_BN_t_392 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p54_BN_ok_392 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_392 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_393 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem p54_BN_ok_393 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_393 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_394 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p54_BN_ok_394 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_394 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_395 : FiniteInitTree4 := .split 2 ⟨false, 39, 160⟩ p54_BN_t_393 p54_BN_t_394

private theorem p54_BN_ok_395 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_395 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_393 p54_BN_ok_394

private def p54_BN_t_396 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p54_BN_t_392 p54_BN_t_395

private theorem p54_BN_ok_396 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_396 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_392 p54_BN_ok_395

private def p54_BN_t_397 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p54_BN_t_391 p54_BN_t_396

private theorem p54_BN_ok_397 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p54_BN_t_397 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_391 p54_BN_ok_396

private def p54_BN_t_398 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk))) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk))) .leafEmpty) .leafEmpty))

private theorem p54_BN_ok_398 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_398 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_399 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem p54_BN_ok_399 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_399 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_400 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p54_BN_t_398 p54_BN_t_399

private theorem p54_BN_ok_400 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_400 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_398 p54_BN_ok_399

private def p54_BN_t_401 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_401 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_401 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_402 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p54_BN_t_400 p54_BN_t_401

private theorem p54_BN_ok_402 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_402 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_400 p54_BN_ok_401

private def p54_BN_t_403 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) .leafEmpty) .leafEmpty)

private theorem p54_BN_ok_403 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_403 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_404 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p54_BN_t_402 p54_BN_t_403

private theorem p54_BN_ok_404 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p54_BN_t_404 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_402 p54_BN_ok_403

private def p54_BN_t_405 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p54_BN_t_397 p54_BN_t_404

private theorem p54_BN_ok_405 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_405 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_397 p54_BN_ok_404

private def p54_BN_t_406 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_BN_ok_406 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_406 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_407 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p54_BN_t_405 p54_BN_t_406

private theorem p54_BN_ok_407 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_407 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_405 p54_BN_ok_406

private def p54_BN_t_408 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p54_BN_ok_408 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_408 = true := by
  prawitz_kernel_rfl

private def p54_BN_t_409 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p54_BN_t_407 p54_BN_t_408

private theorem p54_BN_ok_409 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_409 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_407 p54_BN_ok_408

private def p54_BN_t_410 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_BN_t_384 p54_BN_t_409

private theorem p54_BN_ok_410 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p54_BN_t_410 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_384 p54_BN_ok_409

private def p54_BN_t_411 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p54_BN_t_371 p54_BN_t_410

private theorem p54_BN_ok_411 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_54 pu_BN_54 mu_BN_54 c0_BN cap_BN exp_BN_54 rootBox1011_BN p54_BN_t_411 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_BN_ok_371 p54_BN_ok_410

def entry_BN_54 : DirectPanelEntry1011 :=
  ⟨⟨27, 50⟩, ⟨11, 20⟩, .panel 8 4 exp_BN_54 none none false p54_BN_t_411⟩

theorem entry_BN_54_bounds : entry_BN_54.pL = ⟨27, 50⟩ ∧ entry_BN_54.pU = ⟨11, 20⟩ := ⟨rfl, rfl⟩

theorem entry_BN_54_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_54 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p54_BN_ok_411 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

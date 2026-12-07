module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_55 : SInt := ⟨false, 634106827533765836⟩
private def pu_BN_55 : SInt := ⟨false, 645636042579834307⟩
private def mu_BN_55 : SInt := ⟨false, 573571206526937404⟩

@[expose] def exp_BN_55 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2476911, 2500000⟩, alInit := ⟨2098381, 2500000⟩, blInit := ⟨8848043, 10000000⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 384027, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨9300541, 10000000⟩, hPlusOut := ⟨1083677, 1250000⟩,
    boxQuads := [
      { a := ⟨false, 379289, 625000⟩, fPlus := ⟨false, 1066717, 2500000⟩, fMinus := ⟨false, 3969007, 10000000⟩, qBudget := ⟨6227951, 10000000⟩ },
      { a := ⟨false, 6068929, 10000000⟩, fPlus := ⟨false, 2133529, 5000000⟩, fMinus := ⟨false, 3969279, 10000000⟩, qBudget := ⟨6228391, 10000000⟩ },
      { a := ⟨false, 2744769, 5000000⟩, fPlus := ⟨false, 429303, 1000000⟩, fMinus := ⟨false, 801297, 2000000⟩, qBudget := ⟨6288451, 10000000⟩ }
    ] }

private def p55_BN_t_412 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)

private theorem p55_BN_ok_412 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨true, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_412 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_413 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p55_BN_ok_413 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_413 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_414 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)))))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty) .leafEmpty)))))))

private theorem p55_BN_ok_414 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_414 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_415 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ p55_BN_t_413 p55_BN_t_414

private theorem p55_BN_ok_415 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_415 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_413 p55_BN_ok_414

private def p55_BN_t_416 : FiniteInitTree4 := .split 2 ⟨true, 13, 40⟩ p55_BN_t_412 p55_BN_t_415

private theorem p55_BN_ok_416 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_416 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨true, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_412 p55_BN_ok_415

private def p55_BN_t_417 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty))) .leafEmpty))

private theorem p55_BN_ok_417 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_417 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_418 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p55_BN_t_416 p55_BN_t_417

private theorem p55_BN_ok_418 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_418 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_416 p55_BN_ok_417

private def p55_BN_t_419 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p55_BN_ok_419 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_419 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_420 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)))))

private theorem p55_BN_ok_420 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_420 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_421 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)))))

private theorem p55_BN_ok_421 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_421 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_422 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p55_BN_t_420 p55_BN_t_421

private theorem p55_BN_ok_422 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_422 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_420 p55_BN_ok_421

private def p55_BN_t_423 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p55_BN_ok_423 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_423 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_424 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p55_BN_t_422 p55_BN_t_423

private theorem p55_BN_ok_424 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_424 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_422 p55_BN_ok_423

private def p55_BN_t_425 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))))) .leafEmpty)

private theorem p55_BN_ok_425 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_425 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_426 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))))

private theorem p55_BN_ok_426 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_426 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_427 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p55_BN_t_425 p55_BN_t_426

private theorem p55_BN_ok_427 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_427 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_425 p55_BN_ok_426

private def p55_BN_t_428 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p55_BN_t_424 p55_BN_t_427

private theorem p55_BN_ok_428 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_428 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_424 p55_BN_ok_427

private def p55_BN_t_429 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty))

private theorem p55_BN_ok_429 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p55_BN_t_429 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_430 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p55_BN_t_428 p55_BN_t_429

private theorem p55_BN_ok_430 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_430 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_428 p55_BN_ok_429

private def p55_BN_t_431 : FiniteInitTree4 :=
  .leafEmpty

private theorem p55_BN_ok_431 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_431 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_432 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p55_BN_t_430 p55_BN_t_431

private theorem p55_BN_ok_432 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_432 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_430 p55_BN_ok_431

private def p55_BN_t_433 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p55_BN_ok_433 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_433 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_434 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p55_BN_t_432 p55_BN_t_433

private theorem p55_BN_ok_434 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_434 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_432 p55_BN_ok_433

private def p55_BN_t_435 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p55_BN_t_419 p55_BN_t_434

private theorem p55_BN_ok_435 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_435 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_419 p55_BN_ok_434

private def p55_BN_t_436 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p55_BN_t_418 p55_BN_t_435

private theorem p55_BN_ok_436 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 rootBox1011_BN p55_BN_t_436 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_418 p55_BN_ok_435

def entry_BN_55 : DirectPanelEntry1011 :=
  ⟨⟨11, 20⟩, ⟨14, 25⟩, .panel 8 4 exp_BN_55 none none false p55_BN_t_436⟩

theorem entry_BN_55_bounds : entry_BN_55.pL = ⟨11, 20⟩ ∧ entry_BN_55.pU = ⟨14, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_55_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_55 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p55_BN_ok_436 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

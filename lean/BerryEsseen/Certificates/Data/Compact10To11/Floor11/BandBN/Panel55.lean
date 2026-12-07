module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_55 : SInt := ⟨false, 634106827533765836⟩
private def pu_BN_55 : SInt := ⟨false, 645636042579834307⟩
private def mu_BN_55 : SInt := ⟨false, 573571206526937404⟩

@[expose] def exp_BN_55 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8837351, 10000000⟩, alInit := ⟨8777209, 10000000⟩, blInit := ⟨1130607, 1250000⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 384027, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨14071, 15625⟩, hPlusOut := ⟨9800759, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 6019479, 10000000⟩, fPlus := ⟨false, 34844, 78125⟩, fMinus := ⟨false, 4133259, 10000000⟩, qBudget := ⟨1564619, 2500000⟩ },
      { a := ⟨false, 6019783, 10000000⟩, fPlus := ⟨false, 4460209, 10000000⟩, fMinus := ⟨false, 413351, 1000000⟩, qBudget := ⟨1564729, 2500000⟩ },
      { a := ⟨false, 5378139, 10000000⟩, fPlus := ⟨false, 2242183, 5000000⟩, fMinus := ⟨false, 2083913, 5000000⟩, qBudget := ⟨49367, 78125⟩ }
    ] }

private def p55_BN_t_176 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafEmpty)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))))))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨true, 13, 320⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty))) .leafEmpty)))

private theorem p55_BN_ok_176 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_176 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_177 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p55_BN_ok_177 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_177 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_178 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty)))))

private theorem p55_BN_ok_178 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_178 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_179 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ .leafOk .leafEmpty)) .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty)

private theorem p55_BN_ok_179 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_179 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_180 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))))

private theorem p55_BN_ok_180 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_180 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_181 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p55_BN_t_179 p55_BN_t_180

private theorem p55_BN_ok_181 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_181 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_179 p55_BN_ok_180

private def p55_BN_t_182 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p55_BN_t_178 p55_BN_t_181

private theorem p55_BN_ok_182 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p55_BN_t_182 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_178 p55_BN_ok_181

private def p55_BN_t_183 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty))

private theorem p55_BN_ok_183 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p55_BN_t_183 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_184 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p55_BN_t_182 p55_BN_t_183

private theorem p55_BN_ok_184 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_184 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_182 p55_BN_ok_183

private def p55_BN_t_185 : FiniteInitTree4 :=
  .leafEmpty

private theorem p55_BN_ok_185 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_185 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_186 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p55_BN_t_184 p55_BN_t_185

private theorem p55_BN_ok_186 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_186 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_184 p55_BN_ok_185

private def p55_BN_t_187 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p55_BN_ok_187 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_187 = true := by
  prawitz_kernel_rfl

private def p55_BN_t_188 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p55_BN_t_186 p55_BN_t_187

private theorem p55_BN_ok_188 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_188 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_186 p55_BN_ok_187

private def p55_BN_t_189 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p55_BN_t_177 p55_BN_t_188

private theorem p55_BN_ok_189 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p55_BN_t_189 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_177 p55_BN_ok_188

private def p55_BN_t_190 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p55_BN_t_176 p55_BN_t_189

private theorem p55_BN_ok_190 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_55 pu_BN_55 mu_BN_55 c0_BN cap_BN exp_BN_55 rootBox1011_BN p55_BN_t_190 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_BN_ok_176 p55_BN_ok_189

def entry_BN_55 : DirectPanelEntry1011 :=
  ⟨⟨11, 20⟩, ⟨14, 25⟩, .panel 8 4 exp_BN_55 none none false p55_BN_t_190⟩

theorem entry_BN_55_bounds : entry_BN_55.pL = ⟨11, 20⟩ ∧ entry_BN_55.pU = ⟨14, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_55_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_55 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p55_BN_ok_190 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

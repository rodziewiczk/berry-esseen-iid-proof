module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_57 : SInt := ⟨false, 657165257625902776⟩
private def pu_BN_57 : SInt := ⟨false, 668694472671971247⟩
private def mu_BN_57 : SInt := ⟨false, 570783480635943845⟩

@[expose] def exp_BN_57 : DirectPanelExports1011 :=
  { dBoxHi := ⟨288079, 312500⟩, alInit := ⟨9271137, 10000000⟩, blInit := ⟨8348521, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 1152079, 10000000⟩,
    hMinusOut := ⟨4334763, 5000000⟩, hPlusOut := ⟨4647377, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 5527071, 10000000⟩, fPlus := ⟨false, 5529723, 10000000⟩, fMinus := ⟨false, 4209227, 10000000⟩, qBudget := ⟨6072341, 10000000⟩ },
      { a := ⟨false, 5527321, 10000000⟩, fPlus := ⟨false, 2765003, 5000000⟩, fMinus := ⟨false, 105237, 250000⟩, qBudget := ⟨6072791, 10000000⟩ },
      { a := ⟨false, 989441, 2000000⟩, fPlus := ⟨false, 5568673, 10000000⟩, fMinus := ⟨false, 4244049, 10000000⟩, qBudget := ⟨766777, 1250000⟩ }
    ] }

private def p57_BN_t_440 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty))))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafOk) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))))))

private theorem p57_BN_ok_440 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_440 = true := by
  prawitz_kernel_rfl

private def p57_BN_t_441 : FiniteInitTree4 :=
  (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) .leafEmpty) .leafEmpty))

private theorem p57_BN_ok_441 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_441 = true := by
  prawitz_kernel_rfl

private def p57_BN_t_442 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p57_BN_t_440 p57_BN_t_441

private theorem p57_BN_ok_442 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_442 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p57_BN_ok_440 p57_BN_ok_441

private def p57_BN_t_443 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)) .leafEmpty)) .leafEmpty))) .leafEmpty)

private theorem p57_BN_ok_443 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_443 = true := by
  prawitz_kernel_rfl

private def p57_BN_t_444 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty))))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))

private theorem p57_BN_ok_444 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_444 = true := by
  prawitz_kernel_rfl

private def p57_BN_t_445 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p57_BN_t_443 p57_BN_t_444

private theorem p57_BN_ok_445 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p57_BN_t_445 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p57_BN_ok_443 p57_BN_ok_444

private def p57_BN_t_446 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p57_BN_t_442 p57_BN_t_445

private theorem p57_BN_ok_446 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 rootBox1011_BN p57_BN_t_446 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p57_BN_ok_442 p57_BN_ok_445

def entry_BN_57 : DirectPanelEntry1011 :=
  ⟨⟨57, 100⟩, ⟨29, 50⟩, .panel 8 4 exp_BN_57 none none false p57_BN_t_446⟩

theorem entry_BN_57_bounds : entry_BN_57.pL = ⟨57, 100⟩ ∧ entry_BN_57.pU = ⟨29, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_57_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_57 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p57_BN_ok_446 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

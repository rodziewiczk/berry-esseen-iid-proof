module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_49 : SInt := ⟨false, 564931537257355018⟩
private def pu_BN_49 : SInt := ⟨false, 576460752303423488⟩
private def mu_BN_49 : SInt := ⟨false, 576460752303423488⟩

@[expose] def exp_BN_49 : DirectPanelExports1011 :=
  { dBoxHi := ⟨6367861, 5000000⟩, alInit := ⟨1137637, 2000000⟩, blInit := ⟨8584483, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 1152079, 5000000⟩,
    hMinusOut := ⟨7956171, 5000000⟩, hPlusOut := ⟨13032951, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 767429, 1000000⟩, fPlus := ⟨false, 1140847, 2000000⟩, fMinus := ⟨false, 6704459, 10000000⟩, qBudget := ⟨1485891, 2500000⟩ },
      { a := ⟨false, 7674749, 10000000⟩, fPlus := ⟨false, 356533, 625000⟩, fMinus := ⟨false, 838113, 1250000⟩, qBudget := ⟨1486001, 2500000⟩ },
      { a := ⟨false, 3538311, 5000000⟩, fPlus := ⟨false, 5744503, 10000000⟩, fMinus := ⟨false, 3382841, 5000000⟩, qBudget := ⟨187627, 312500⟩ }
    ] }

private def p49_BN_t_148 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty)))

private theorem p49_BN_ok_148 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_49 pu_BN_49 mu_BN_49 c0_BN cap_BN exp_BN_49 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p49_BN_t_148 = true := by
  prawitz_kernel_rfl

private def p49_BN_t_149 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty)) (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))))

private theorem p49_BN_ok_149 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_49 pu_BN_49 mu_BN_49 c0_BN cap_BN exp_BN_49 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p49_BN_t_149 = true := by
  prawitz_kernel_rfl

private def p49_BN_t_150 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p49_BN_t_148 p49_BN_t_149

private theorem p49_BN_ok_150 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_49 pu_BN_49 mu_BN_49 c0_BN cap_BN exp_BN_49 rootBox1011_BN p49_BN_t_150 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p49_BN_ok_148 p49_BN_ok_149

def entry_BN_49 : DirectPanelEntry1011 :=
  ⟨⟨49, 100⟩, ⟨1, 2⟩, .panel 8 4 exp_BN_49 (some 76) (some 80) false p49_BN_t_150⟩

theorem entry_BN_49_bounds : entry_BN_49.pL = ⟨49, 100⟩ ∧ entry_BN_49.pU = ⟨1, 2⟩ := ⟨rfl, rfl⟩

theorem entry_BN_49_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_49 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p49_BN_ok_150 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

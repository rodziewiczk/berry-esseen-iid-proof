module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_56 : SInt := ⟨false, 645636042579834306⟩
private def pu_BN_56 : SInt := ⟨false, 657165257625902777⟩
private def mu_BN_56 : SInt := ⟨false, 572295184464628597⟩

@[expose] def exp_BN_56 : DirectPanelExports1011 :=
  { dBoxHi := ⟨11030303, 10000000⟩, alInit := ⟨1604451, 2000000⟩, blInit := ⟨32327, 40000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨6130727, 5000000⟩, hPlusOut := ⟨11481203, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 6251523, 10000000⟩, fPlus := ⟨false, 5792873, 10000000⟩, fMinus := ⟨false, 5612483, 10000000⟩, qBudget := ⟨5946633, 10000000⟩ },
      { a := ⟨false, 1250369, 2000000⟩, fPlus := ⟨false, 1448289, 2500000⟩, fMinus := ⟨false, 1122569, 2000000⟩, qBudget := ⟨5947073, 10000000⟩ },
      { a := ⟨false, 5681551, 10000000⟩, fPlus := ⟨false, 5831823, 10000000⟩, fMinus := ⟨false, 2831121, 5000000⟩, qBudget := ⟨6007133, 10000000⟩ }
    ] }

private def p56_BN_t_437 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p56_BN_ok_437 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_56 pu_BN_56 mu_BN_56 c0_BN cap_BN exp_BN_56 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p56_BN_t_437 = true := by
  prawitz_kernel_rfl

private def p56_BN_t_438 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty)))

private theorem p56_BN_ok_438 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_56 pu_BN_56 mu_BN_56 c0_BN cap_BN exp_BN_56 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p56_BN_t_438 = true := by
  prawitz_kernel_rfl

private def p56_BN_t_439 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p56_BN_t_437 p56_BN_t_438

private theorem p56_BN_ok_439 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_56 pu_BN_56 mu_BN_56 c0_BN cap_BN exp_BN_56 rootBox1011_BN p56_BN_t_439 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p56_BN_ok_437 p56_BN_ok_438

def entry_BN_56 : DirectPanelEntry1011 :=
  ⟨⟨14, 25⟩, ⟨57, 100⟩, .panel 8 4 exp_BN_56 (some 76) (some 68) false p56_BN_t_439⟩

theorem entry_BN_56_bounds : entry_BN_56.pL = ⟨14, 25⟩ ∧ entry_BN_56.pU = ⟨57, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_56_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_56 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p56_BN_ok_439 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

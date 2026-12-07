module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_50 : SInt := ⟨false, 576460752303423488⟩
private def pu_BN_50 : SInt := ⟨false, 587989967349491958⟩
private def mu_BN_50 : SInt := ⟨false, 576460752303423488⟩

@[expose] def exp_BN_50 : DirectPanelExports1011 :=
  { dBoxHi := ⟨12703243, 10000000⟩, alInit := ⟨1162259, 2000000⟩, blInit := ⟨4287537, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 1152079, 5000000⟩,
    hMinusOut := ⟨7930329, 5000000⟩, hPlusOut := ⟨6515201, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 7671743, 10000000⟩, fPlus := ⟨false, 2879423, 5000000⟩, fMinus := ⟨false, 3332721, 5000000⟩, qBudget := ⟨5940681, 10000000⟩ },
      { a := ⟨false, 7672201, 10000000⟩, fPlus := ⟨false, 2879569, 5000000⟩, fMinus := ⟨false, 6665887, 10000000⟩, qBudget := ⟨5941121, 10000000⟩ },
      { a := ⟨false, 7074041, 10000000⟩, fPlus := ⟨false, 2899557, 5000000⟩, fMinus := ⟨false, 1345333, 2000000⟩, qBudget := ⟨6001181, 10000000⟩ }
    ] }

private def p50_BN_t_151 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty)))

private theorem p50_BN_ok_151 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_50 pu_BN_50 mu_BN_50 c0_BN cap_BN exp_BN_50 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p50_BN_t_151 = true := by
  prawitz_kernel_rfl

private def p50_BN_t_152 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty)) (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))))

private theorem p50_BN_ok_152 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_50 pu_BN_50 mu_BN_50 c0_BN cap_BN exp_BN_50 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p50_BN_t_152 = true := by
  prawitz_kernel_rfl

private def p50_BN_t_153 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p50_BN_t_151 p50_BN_t_152

private theorem p50_BN_ok_153 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_50 pu_BN_50 mu_BN_50 c0_BN cap_BN exp_BN_50 rootBox1011_BN p50_BN_t_153 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p50_BN_ok_151 p50_BN_ok_152

def entry_BN_50 : DirectPanelEntry1011 :=
  ⟨⟨1, 2⟩, ⟨51, 100⟩, .panel 8 4 exp_BN_50 (some 76) (some 80) false p50_BN_t_153⟩

theorem entry_BN_50_bounds : entry_BN_50.pL = ⟨1, 2⟩ ∧ entry_BN_50.pU = ⟨51, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_50_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_50 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p50_BN_ok_153 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_57 : SInt := ⟨false, 657165257625902776⟩
private def pu_BN_57 : SInt := ⟨false, 668694472671971247⟩
private def mu_BN_57 : SInt := ⟨false, 570783480635943845⟩

@[expose] def exp_BN_57 : DirectPanelExports1011 :=
  { dBoxHi := ⟨5025703, 5000000⟩, alInit := ⟨8420079, 10000000⟩, blInit := ⟨64047, 78125⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨12356301, 10000000⟩, hPlusOut := ⟨11156247, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 625731, 1000000⟩, fPlus := ⟨false, 2889201, 5000000⟩, fMinus := ⟨false, 1398423, 2500000⟩, qBudget := ⟨5964423, 10000000⟩ },
      { a := ⟨false, 1564409, 2500000⟩, fPlus := ⟨false, 2889347, 5000000⟩, fMinus := ⟨false, 349629, 625000⟩, qBudget := ⟨5964863, 10000000⟩ },
      { a := ⟨false, 2820763, 5000000⟩, fPlus := ⟨false, 581867, 1000000⟩, fMinus := ⟨false, 1128977, 2000000⟩, qBudget := ⟨6024923, 10000000⟩ }
    ] }

private def p57_BN_t_194 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p57_BN_ok_194 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_57 pu_BN_57 mu_BN_57 c0_BN cap_BN exp_BN_57 rootBox1011_BN p57_BN_t_194 = true := by
  prawitz_kernel_rfl

def entry_BN_57 : DirectPanelEntry1011 :=
  ⟨⟨57, 100⟩, ⟨29, 50⟩, .panel 8 4 exp_BN_57 none none false p57_BN_t_194⟩

theorem entry_BN_57_bounds : entry_BN_57.pL = ⟨57, 100⟩ ∧ entry_BN_57.pU = ⟨29, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_57_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_57 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p57_BN_ok_194 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

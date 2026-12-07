module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_58 : SInt := ⟨false, 668694472671971246⟩
private def pu_BN_58 : SInt := ⟨false, 680223687718039716⟩
private def mu_BN_58 : SInt := ⟨false, 569034216698087065⟩

@[expose] def exp_BN_58 : DirectPanelExports1011 :=
  { dBoxHi := ⟨9991359, 10000000⟩, alInit := ⟨4320829, 5000000⟩, blInit := ⟨8184209, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨6122977, 5000000⟩, hPlusOut := ⟨1114253, 1000000⟩,
    boxQuads := [
      { a := ⟨false, 3123947, 5000000⟩, fPlus := ⟨false, 5766557, 10000000⟩, fMinus := ⟨false, 5285957, 10000000⟩, qBudget := ⟨2985689, 5000000⟩ },
      { a := ⟨false, 6248219, 10000000⟩, fPlus := ⟨false, 115337, 200000⟩, fMinus := ⟨false, 2643157, 5000000⟩, qBudget := ⟨2985909, 5000000⟩ },
      { a := ⟨false, 351999, 625000⟩, fPlus := ⟨false, 232273, 400000⟩, fMinus := ⟨false, 333441, 625000⟩, qBudget := ⟨3015939, 5000000⟩ }
    ] }

private def p58_BN_t_195 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p58_BN_ok_195 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_58 pu_BN_58 mu_BN_58 c0_BN cap_BN exp_BN_58 rootBox1011_BN p58_BN_t_195 = true := by
  prawitz_kernel_rfl

def entry_BN_58 : DirectPanelEntry1011 :=
  ⟨⟨29, 50⟩, ⟨59, 100⟩, .panel 8 4 exp_BN_58 none none false p58_BN_t_195⟩

theorem entry_BN_58_bounds : entry_BN_58.pL = ⟨29, 50⟩ ∧ entry_BN_58.pU = ⟨59, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_58_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_58 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p58_BN_ok_195 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

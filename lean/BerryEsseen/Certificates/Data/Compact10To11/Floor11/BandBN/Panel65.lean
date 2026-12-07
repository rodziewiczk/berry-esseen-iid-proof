module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_65 : SInt := ⟨false, 749398977994450534⟩
private def pu_BN_65 : SInt := ⟨false, 760928193040519005⟩
private def mu_BN_65 : SInt := ⟨false, 549908509700539516⟩

@[expose] def exp_BN_65 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2212207, 2000000⟩, alInit := ⟨1412143, 1250000⟩, blInit := ⟨599091, 1000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 3072211, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨2678541, 2000000⟩, hPlusOut := ⟨20055519, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 2179263, 5000000⟩, fPlus := ⟨false, 9367377, 10000000⟩, fMinus := ⟨false, 3570323, 5000000⟩, qBudget := ⟨2335361, 5000000⟩ },
      { a := ⟨false, 4358659, 10000000⟩, fPlus := ⟨false, 2342029, 2500000⟩, fMinus := ⟨false, 1785267, 2500000⟩, qBudget := ⟨2335581, 5000000⟩ },
      { a := ⟨false, 929057, 2500000⟩, fPlus := ⟨false, 4734523, 5000000⟩, fMinus := ⟨false, 7198603, 10000000⟩, qBudget := ⟨2365611, 5000000⟩ }
    ] }

private def p65_BN_t_202 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p65_BN_ok_202 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_65 pu_BN_65 mu_BN_65 c0_BN cap_BN exp_BN_65 rootBox1011_BN p65_BN_t_202 = true := by
  prawitz_kernel_rfl

def entry_BN_65 : DirectPanelEntry1011 :=
  ⟨⟨13, 20⟩, ⟨33, 50⟩, .panel 8 4 exp_BN_65 none none false p65_BN_t_202⟩

theorem entry_BN_65_bounds : entry_BN_65.pL = ⟨13, 20⟩ ∧ entry_BN_65.pU = ⟨33, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_65_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_65 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p65_BN_ok_202 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

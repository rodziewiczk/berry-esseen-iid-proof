module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_65 : SInt := ⟨false, 749398977994450534⟩
private def pu_BN_65 : SInt := ⟨false, 760928193040519005⟩
private def mu_BN_65 : SInt := ⟨false, 549908509700539516⟩

@[expose] def exp_BN_65 : DirectPanelExports1011 :=
  { dBoxHi := ⟨6523499, 5000000⟩, alInit := ⟨10636971, 10000000⟩, blInit := ⟨2820409, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 3072211, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨7067677, 5000000⟩, hPlusOut := ⟨21384031, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 2237173, 5000000⟩, fPlus := ⟨false, 9700889, 10000000⟩, fMinus := ⟨false, 7154883, 10000000⟩, qBudget := ⟨453651, 1000000⟩ },
      { a := ⟨false, 2237243, 5000000⟩, fPlus := ⟨false, 2425407, 2500000⟩, fMinus := ⟨false, 1431061, 2000000⟩, qBudget := ⟨90739, 200000⟩ },
      { a := ⟨false, 486639, 1250000⟩, fPlus := ⟨false, 4901279, 5000000⟩, fMinus := ⟨false, 180321, 250000⟩, qBudget := ⟨459701, 1000000⟩ }
    ] }

private def p65_BN_t_458 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p65_BN_ok_458 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_65 pu_BN_65 mu_BN_65 c0_BN cap_BN exp_BN_65 rootBox1011_BN p65_BN_t_458 = true := by
  prawitz_kernel_rfl

def entry_BN_65 : DirectPanelEntry1011 :=
  ⟨⟨13, 20⟩, ⟨33, 50⟩, .panel 8 4 exp_BN_65 none none false p65_BN_t_458⟩

theorem entry_BN_65_bounds : entry_BN_65.pL = ⟨13, 20⟩ ∧ entry_BN_65.pU = ⟨33, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_65_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_65 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p65_BN_ok_458 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

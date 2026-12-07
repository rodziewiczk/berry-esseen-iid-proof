module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_64 : SInt := ⟨false, 737869762948382064⟩
private def pu_BN_64 : SInt := ⟨false, 749398977994450535⟩
private def mu_BN_64 : SInt := ⟨false, 553402322211286550⟩

@[expose] def exp_BN_64 : DirectPanelExports1011 :=
  { dBoxHi := ⟨11102223, 10000000⟩, alInit := ⟨2741067, 2500000⟩, blInit := ⟨6072517, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 3072211, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨1678521, 1250000⟩, hPlusOut := ⟨10239431, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 136987, 312500⟩, fPlus := ⟨false, 9517399, 10000000⟩, fMinus := ⟨false, 3575319, 5000000⟩, qBudget := ⟨185897, 400000⟩ },
      { a := ⟨false, 109593, 250000⟩, fPlus := ⟨false, 475907, 500000⟩, fMinus := ⟨false, 357553, 500000⟩, qBudget := ⟨929573, 2000000⟩ },
      { a := ⟨false, 3741623, 10000000⟩, fPlus := ⟨false, 1202423, 1250000⟩, fMinus := ⟨false, 7208729, 10000000⟩, qBudget := ⟨188317, 400000⟩ }
    ] }

private def p64_BN_t_201 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p64_BN_ok_201 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_64 pu_BN_64 mu_BN_64 c0_BN cap_BN exp_BN_64 rootBox1011_BN p64_BN_t_201 = true := by
  prawitz_kernel_rfl

def entry_BN_64 : DirectPanelEntry1011 :=
  ⟨⟨16, 25⟩, ⟨13, 20⟩, .panel 8 4 exp_BN_64 none none false p64_BN_t_201⟩

theorem entry_BN_64_bounds : entry_BN_64.pL = ⟨16, 25⟩ ∧ entry_BN_64.pU = ⟨13, 20⟩ := ⟨rfl, rfl⟩

theorem entry_BN_64_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_64 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p64_BN_ok_201 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_61 : SInt := ⟨false, 703282117810176655⟩
private def pu_B0_61 : SInt := ⟨false, 714811332856245126⟩
private def mu_B0_61 : SInt := ⟨false, 562337390004640798⟩

@[expose] def exp_B0_61 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8644519, 10000000⟩, alInit := ⟨4909883, 5000000⟩, blInit := ⟨6590329, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 2532571, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨6135371, 5000000⟩, hPlusOut := ⟨14607401, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 934599, 2500000⟩, fPlus := ⟨false, 3516267, 5000000⟩, fMinus := ⟨false, 5486507, 10000000⟩, qBudget := ⟨4814363, 10000000⟩ },
      { a := ⟨false, 747699, 2000000⟩, fPlus := ⟨false, 439567, 625000⟩, fMinus := ⟨false, 219471, 400000⟩, qBudget := ⟨4814763, 10000000⟩ },
      { a := ⟨false, 356867, 1250000⟩, fPlus := ⟨false, 1788699, 2500000⟩, fMinus := ⟨false, 5547567, 10000000⟩, qBudget := ⟨4905363, 10000000⟩ }
    ] }

private def p61_B0_t_541 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ .leafEmpty (.split 2 ⟨true, 263, 2000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p61_B0_ok_541 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_61 pu_B0_61 mu_B0_61 c0_B0 cap_B0 exp_B0_61 rootBox1011_B0 p61_B0_t_541 = true := by
  prawitz_kernel_rfl

def entry_B0_61 : DirectPanelEntry1011 :=
  ⟨⟨61, 100⟩, ⟨31, 50⟩, .panel 8 4 exp_B0_61 none none false p61_B0_t_541⟩

theorem entry_B0_61_bounds : entry_B0_61.pL = ⟨61, 100⟩ ∧ entry_B0_61.pU = ⟨31, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_61_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_61 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p61_B0_ok_541 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

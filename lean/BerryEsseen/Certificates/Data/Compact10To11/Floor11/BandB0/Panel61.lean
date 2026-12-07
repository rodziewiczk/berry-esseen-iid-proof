module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_61 : SInt := ⟨false, 703282117810176655⟩
private def pu_B0_61 : SInt := ⟨false, 714811332856245126⟩
private def mu_B0_61 : SInt := ⟨false, 562337390004640798⟩

@[expose] def exp_B0_61 : DirectPanelExports1011 :=
  { dBoxHi := ⟨9061219, 10000000⟩, alInit := ⟨9641689, 10000000⟩, blInit := ⟨6064933, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 2532571, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨7747489, 5000000⟩, hPlusOut := ⟨18257749, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 382731, 1000000⟩, fPlus := ⟨false, 8141863, 10000000⟩, fMinus := ⟨false, 1280271, 2000000⟩, qBudget := ⟨4459401, 10000000⟩ },
      { a := ⟨false, 3827417, 10000000⟩, fPlus := ⟨false, 1017811, 1250000⟩, fMinus := ⟨false, 3200853, 5000000⟩, qBudget := ⟨4459801, 10000000⟩ },
      { a := ⟨false, 1427513, 5000000⟩, fPlus := ⟨false, 8284103, 10000000⟩, fMinus := ⟨false, 324063, 500000⟩, qBudget := ⟨4550401, 10000000⟩ }
    ] }

private def p61_B0_t_749 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p61_B0_ok_749 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_61 pu_B0_61 mu_B0_61 c0_B0 cap_B0 exp_B0_61 rootBox1011_B0 p61_B0_t_749 = true := by
  prawitz_kernel_rfl

def entry_B0_61 : DirectPanelEntry1011 :=
  ⟨⟨61, 100⟩, ⟨31, 50⟩, .panel 8 4 exp_B0_61 none none false p61_B0_t_749⟩

theorem entry_B0_61_bounds : entry_B0_61.pL = ⟨61, 100⟩ ∧ entry_B0_61.pU = ⟨31, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_61_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_61 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p61_B0_ok_749 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_60 : SInt := ⟨false, 691752902764108185⟩
private def pu_B0_60 : SInt := ⟨false, 703282117810176656⟩
private def mu_B0_60 : SInt := ⟨false, 564813879953724058⟩

@[expose] def exp_B0_60 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7722071, 10000000⟩, alInit := ⟨4979313, 5000000⟩, blInit := ⟨868183, 1250000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 2532571, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨2814753, 2500000⟩, hPlusOut := ⟨2828713, 2000000⟩,
    boxQuads := [
      { a := ⟨false, 3664841, 10000000⟩, fPlus := ⟨false, 6661519, 10000000⟩, fMinus := ⟨false, 2645887, 5000000⟩, qBudget := ⟨2449619, 5000000⟩ },
      { a := ⟨false, 458117, 1250000⟩, fPlus := ⟨false, 832757, 1250000⟩, fMinus := ⟨false, 2646021, 5000000⟩, qBudget := ⟨2449819, 5000000⟩ },
      { a := ⟨false, 2689947, 10000000⟩, fPlus := ⟨false, 6783781, 10000000⟩, fMinus := ⟨false, 2676417, 5000000⟩, qBudget := ⟨2495119, 5000000⟩ }
    ] }

private def p60_B0_t_748 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p60_B0_ok_748 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_60 pu_B0_60 mu_B0_60 c0_B0 cap_B0 exp_B0_60 rootBox1011_B0 p60_B0_t_748 = true := by
  prawitz_kernel_rfl

def entry_B0_60 : DirectPanelEntry1011 :=
  ⟨⟨3, 5⟩, ⟨61, 100⟩, .panel 8 4 exp_B0_60 none none false p60_B0_t_748⟩

theorem entry_B0_60_bounds : entry_B0_60.pL = ⟨3, 5⟩ ∧ entry_B0_60.pU = ⟨61, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_60_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_60 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p60_B0_ok_748 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

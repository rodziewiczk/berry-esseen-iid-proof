module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_60 : SInt := ⟨false, 691752902764108185⟩
private def pu_B0_60 : SInt := ⟨false, 703282117810176656⟩
private def mu_B0_60 : SInt := ⟨false, 564813879953724058⟩

@[expose] def exp_B0_60 : DirectPanelExports1011 :=
  { dBoxHi := ⟨4021167, 5000000⟩, alInit := ⟨10483987, 10000000⟩, blInit := ⟨7311853, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨10499999, 10000000⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨1792479, 2000000⟩, hPlusOut := ⟨1205801, 1000000⟩,
    boxQuads := [
      { a := ⟨false, 55679, 156250⟩, fPlus := ⟨false, 6373297, 10000000⟩, fMinus := ⟨false, 4830859, 10000000⟩, qBudget := ⟨2695071, 5000000⟩ },
      { a := ⟨false, 1781769, 5000000⟩, fPlus := ⟨false, 6373683, 10000000⟩, fMinus := ⟨false, 1207777, 2500000⟩, qBudget := ⟨2695281, 5000000⟩ },
      { a := ⟨false, 2630811, 10000000⟩, fPlus := ⟨false, 6461173, 10000000⟩, fMinus := ⟨false, 977511, 2000000⟩, qBudget := ⟨1371423, 2500000⟩ }
    ] }

private def p60_B0_t_540 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk)) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p60_B0_ok_540 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_60 pu_B0_60 mu_B0_60 c0_B0 cap_B0 exp_B0_60 rootBox1011_B0 p60_B0_t_540 = true := by
  prawitz_kernel_rfl

def entry_B0_60 : DirectPanelEntry1011 :=
  ⟨⟨3, 5⟩, ⟨61, 100⟩, .panel 8 4 exp_B0_60 none none false p60_B0_t_540⟩

theorem entry_B0_60_bounds : entry_B0_60.pL = ⟨3, 5⟩ ∧ entry_B0_60.pU = ⟨61, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_60_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_60 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p60_B0_ok_540 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

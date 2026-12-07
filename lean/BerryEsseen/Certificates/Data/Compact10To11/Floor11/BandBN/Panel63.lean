module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_63 : SInt := ⟨false, 726340547902313594⟩
private def pu_BN_63 : SInt := ⟨false, 737869762948382065⟩
private def mu_BN_63 : SInt := ⟨false, 556635469420934307⟩

@[expose] def exp_BN_63 : DirectPanelExports1011 :=
  { dBoxHi := ⟨11167621, 10000000⟩, alInit := ⟨1331453, 1250000⟩, blInit := ⟨615797, 1000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 3072211, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨13649533, 10000000⟩, hPlusOut := ⟨20513503, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 440553, 1000000⟩, fPlus := ⟨false, 9522939, 10000000⟩, fMinus := ⟨false, 7159663, 10000000⟩, qBudget := ⟨4642277, 10000000⟩ },
      { a := ⟨false, 1101417, 2500000⟩, fPlus := ⟨false, 59523, 62500⟩, fMinus := ⟨false, 7160087, 10000000⟩, qBudget := ⟨4642717, 10000000⟩ },
      { a := ⟨false, 3763863, 10000000⟩, fPlus := ⟨false, 9624943, 10000000⟩, fMinus := ⟨false, 1804469, 2500000⟩, qBudget := ⟨4702777, 10000000⟩ }
    ] }

private def p63_BN_t_200 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p63_BN_ok_200 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_63 pu_BN_63 mu_BN_63 c0_BN cap_BN exp_BN_63 rootBox1011_BN p63_BN_t_200 = true := by
  prawitz_kernel_rfl

def entry_BN_63 : DirectPanelEntry1011 :=
  ⟨⟨63, 100⟩, ⟨16, 25⟩, .panel 8 4 exp_BN_63 none none false p63_BN_t_200⟩

theorem entry_BN_63_bounds : entry_BN_63.pL = ⟨63, 100⟩ ∧ entry_BN_63.pU = ⟨16, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_63_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_63 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p63_BN_ok_200 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_63 : SInt := ⟨false, 726340547902313594⟩
private def pu_BN_63 : SInt := ⟨false, 737869762948382065⟩
private def mu_BN_63 : SInt := ⟨false, 556635469420934307⟩

@[expose] def exp_BN_63 : DirectPanelExports1011 :=
  { dBoxHi := ⟨5151407, 5000000⟩, alInit := ⟨11028031, 10000000⟩, blInit := ⟨318779, 500000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨10630971, 10000000⟩, hPlusOut := ⟨2703649, 2000000⟩,
    boxQuads := [
      { a := ⟨false, 2192341, 5000000⟩, fPlus := ⟨false, 7728079, 10000000⟩, fMinus := ⟨false, 2866563, 5000000⟩, qBudget := ⟨5392851, 10000000⟩ },
      { a := ⟨false, 548101, 1250000⟩, fPlus := ⟨false, 3864273, 5000000⟩, fMinus := ⟨false, 5733437, 10000000⟩, qBudget := ⟨5393291, 10000000⟩ },
      { a := ⟨false, 1900659, 5000000⟩, fPlus := ⟨false, 1558467, 2000000⟩, fMinus := ⟨false, 360993, 625000⟩, qBudget := ⟨5453351, 10000000⟩ }
    ] }

private def p63_BN_t_456 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p63_BN_ok_456 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_63 pu_BN_63 mu_BN_63 c0_BN cap_BN exp_BN_63 rootBox1011_BN p63_BN_t_456 = true := by
  prawitz_kernel_rfl

def entry_BN_63 : DirectPanelEntry1011 :=
  ⟨⟨63, 100⟩, ⟨16, 25⟩, .panel 8 4 exp_BN_63 none none false p63_BN_t_456⟩

theorem entry_BN_63_bounds : entry_BN_63.pL = ⟨63, 100⟩ ∧ entry_BN_63.pU = ⟨16, 25⟩ := ⟨rfl, rfl⟩

theorem entry_BN_63_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_63 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p63_BN_ok_456 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_58 : SInt := ⟨false, 668694472671971246⟩
private def pu_B0_58 : SInt := ⟨false, 680223687718039716⟩
private def mu_B0_58 : SInt := ⟨false, 569034216698087065⟩

@[expose] def exp_B0_58 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2313009, 2500000⟩, alInit := ⟨8631137, 10000000⟩, blInit := ⟨7434201, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 633143, 5000000⟩,
    hMinusOut := ⟨3471971, 2500000⟩, hPlusOut := ⟨326161, 250000⟩,
    boxQuads := [
      { a := ⟨false, 264197, 500000⟩, fPlus := ⟨false, 6361097, 10000000⟩, fMinus := ⟨false, 6086597, 10000000⟩, qBudget := ⟨1300729, 2500000⟩ },
      { a := ⟨false, 2642097, 5000000⟩, fPlus := ⟨false, 6361483, 10000000⟩, fMinus := ⟨false, 6086983, 10000000⟩, qBudget := ⟨1300829, 2500000⟩ },
      { a := ⟨false, 4295179, 10000000⟩, fPlus := ⟨false, 3224487, 5000000⟩, fMinus := ⟨false, 6174473, 10000000⟩, qBudget := ⟨1323479, 2500000⟩ }
    ] }

private def p58_B0_t_746 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ .leafEmpty (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk))))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p58_B0_ok_746 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_58 pu_B0_58 mu_B0_58 c0_B0 cap_B0 exp_B0_58 rootBox1011_B0 p58_B0_t_746 = true := by
  prawitz_kernel_rfl

def entry_B0_58 : DirectPanelEntry1011 :=
  ⟨⟨29, 50⟩, ⟨59, 100⟩, .panel 8 4 exp_B0_58 none none false p58_B0_t_746⟩

theorem entry_B0_58_bounds : entry_B0_58.pL = ⟨29, 50⟩ ∧ entry_B0_58.pU = ⟨59, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_58_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_58 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p58_B0_ok_746 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_59 : SInt := ⟨false, 680223687718039715⟩
private def pu_B0_59 : SInt := ⟨false, 691752902764108186⟩
private def mu_B0_59 : SInt := ⟨false, 567045194125098949⟩

@[expose] def exp_B0_59 : DirectPanelExports1011 :=
  { dBoxHi := ⟨3598647, 5000000⟩, alInit := ⟨5133823, 5000000⟩, blInit := ⟨7498093, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨10127123, 10000000⟩, hPlusOut := ⟨3210149, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 1749141, 5000000⟩, fPlus := ⟨false, 6361097, 10000000⟩, fMinus := ⟨false, 1169101, 2500000⟩, qBudget := ⟨1301909, 2500000⟩ },
      { a := ⟨false, 3498361, 10000000⟩, fPlus := ⟨false, 6361483, 10000000⟩, fMinus := ⟨false, 4676653, 10000000⟩, qBudget := ⟨1302009, 2500000⟩ },
      { a := ⟨false, 1234929, 5000000⟩, fPlus := ⟨false, 3224487, 5000000⟩, fMinus := ⟨false, 47331, 100000⟩, qBudget := ⟨1324659, 2500000⟩ }
    ] }

private def p59_B0_t_747 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ .leafEmpty (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk))))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p59_B0_ok_747 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_59 pu_B0_59 mu_B0_59 c0_B0 cap_B0 exp_B0_59 rootBox1011_B0 p59_B0_t_747 = true := by
  prawitz_kernel_rfl

def entry_B0_59 : DirectPanelEntry1011 :=
  ⟨⟨59, 100⟩, ⟨3, 5⟩, .panel 8 4 exp_B0_59 none none false p59_B0_t_747⟩

theorem entry_B0_59_bounds : entry_B0_59.pL = ⟨59, 100⟩ ∧ entry_B0_59.pU = ⟨3, 5⟩ := ⟨rfl, rfl⟩

theorem entry_B0_59_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_59 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p59_B0_ok_747 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

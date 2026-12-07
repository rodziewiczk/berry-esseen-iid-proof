module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_64 : SInt := ⟨false, 737869762948382064⟩
private def pu_BN_64 : SInt := ⟨false, 749398977994450535⟩
private def mu_BN_64 : SInt := ⟨false, 553402322211286550⟩

@[expose] def exp_BN_64 : DirectPanelExports1011 :=
  { dBoxHi := ⟨5139031, 5000000⟩, alInit := ⟨2269157, 2000000⟩, blInit := ⟨6283819, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨10371303, 10000000⟩, hPlusOut := ⟨21117, 15625⟩,
    boxQuads := [
      { a := ⟨false, 2170547, 5000000⟩, fPlus := ⟨false, 7728079, 10000000⟩, fMinus := ⟨false, 2798587, 5000000⟩, qBudget := ⟨5396789, 10000000⟩ },
      { a := ⟨false, 868243, 2000000⟩, fPlus := ⟨false, 3864273, 5000000⟩, fMinus := ⟨false, 1119497, 2000000⟩, qBudget := ⟨5397229, 10000000⟩ },
      { a := ⟨false, 469643, 1250000⟩, fPlus := ⟨false, 1558467, 2000000⟩, fMinus := ⟨false, 5639937, 10000000⟩, qBudget := ⟨5457289, 10000000⟩ }
    ] }

private def p64_BN_t_457 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p64_BN_ok_457 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_64 pu_BN_64 mu_BN_64 c0_BN cap_BN exp_BN_64 rootBox1011_BN p64_BN_t_457 = true := by
  prawitz_kernel_rfl

def entry_BN_64 : DirectPanelEntry1011 :=
  ⟨⟨16, 25⟩, ⟨13, 20⟩, .panel 8 4 exp_BN_64 none none false p64_BN_t_457⟩

theorem entry_BN_64_bounds : entry_BN_64.pL = ⟨16, 25⟩ ∧ entry_BN_64.pU = ⟨13, 20⟩ := ⟨rfl, rfl⟩

theorem entry_BN_64_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_64 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p64_BN_ok_457 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

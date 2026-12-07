module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_60 : SInt := ⟨false, 691752902764108185⟩
private def pu_BN_60 : SInt := ⟨false, 703282117810176656⟩
private def mu_BN_60 : SInt := ⟨false, 564813879953724058⟩

@[expose] def exp_BN_60 : DirectPanelExports1011 :=
  { dBoxHi := ⟨11408039, 10000000⟩, alInit := ⟨8514239, 10000000⟩, blInit := ⟨1298229, 2000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨1475253, 1000000⟩, hPlusOut := ⟨3552801, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 6499513, 10000000⟩, fPlus := ⟨false, 1544667, 2000000⟩, fMinus := ⟨false, 287111, 400000⟩, qBudget := ⟨5470991, 10000000⟩ },
      { a := ⟨false, 6499849, 10000000⟩, fPlus := ⟨false, 1930951, 2500000⟩, fMinus := ⟨false, 3589121, 5000000⟩, qBudget := ⟨5471431, 10000000⟩ },
      { a := ⟨false, 5885037, 10000000⟩, fPlus := ⟨false, 1557553, 2000000⟩, fMinus := ⟨false, 7242031, 10000000⟩, qBudget := ⟨5531491, 10000000⟩ }
    ] }

private def p60_BN_t_197 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk) (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p60_BN_ok_197 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_60 pu_BN_60 mu_BN_60 c0_BN cap_BN exp_BN_60 rootBox1011_BN p60_BN_t_197 = true := by
  prawitz_kernel_rfl

def entry_BN_60 : DirectPanelEntry1011 :=
  ⟨⟨3, 5⟩, ⟨61, 100⟩, .panel 8 4 exp_BN_60 none none false p60_BN_t_197⟩

theorem entry_BN_60_bounds : entry_BN_60.pL = ⟨3, 5⟩ ∧ entry_BN_60.pU = ⟨61, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_60_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_60 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p60_BN_ok_197 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

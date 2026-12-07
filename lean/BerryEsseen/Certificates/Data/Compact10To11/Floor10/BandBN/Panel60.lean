module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_60 : SInt := ⟨false, 691752902764108185⟩
private def pu_BN_60 : SInt := ⟨false, 703282117810176656⟩
private def mu_BN_60 : SInt := ⟨false, 564813879953724058⟩

@[expose] def exp_BN_60 : DirectPanelExports1011 :=
  { dBoxHi := ⟨4985089, 5000000⟩, alInit := ⟨617377, 625000⟩, blInit := ⟨3611967, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 768053, 10000000⟩,
    hMinusOut := ⟨11090543, 10000000⟩, hPlusOut := ⟨3169451, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 127649, 250000⟩, fPlus := ⟨false, 137307, 200000⟩, fMinus := ⟨false, 114883, 200000⟩, qBudget := ⟨5415251, 10000000⟩ },
      { a := ⟨false, 204247, 400000⟩, fPlus := ⟨false, 429111, 625000⟩, fMinus := ⟨false, 1436117, 2500000⟩, qBudget := ⟨5415691, 10000000⟩ },
      { a := ⟨false, 4534843, 10000000⟩, fPlus := ⟨false, 3461901, 5000000⟩, fMinus := ⟨false, 578791, 1000000⟩, qBudget := ⟨5475751, 10000000⟩ }
    ] }

private def p60_BN_t_453 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk)) (.split 2 ⟨true, 13, 80⟩ .leafOk (.split 1 ⟨true, 307221, 4000000⟩ .leafOk .leafEmpty))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p60_BN_ok_453 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_60 pu_BN_60 mu_BN_60 c0_BN cap_BN exp_BN_60 rootBox1011_BN p60_BN_t_453 = true := by
  prawitz_kernel_rfl

def entry_BN_60 : DirectPanelEntry1011 :=
  ⟨⟨3, 5⟩, ⟨61, 100⟩, .panel 8 4 exp_BN_60 none none false p60_BN_t_453⟩

theorem entry_BN_60_bounds : entry_BN_60.pL = ⟨3, 5⟩ ∧ entry_BN_60.pU = ⟨61, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_60_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_60 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p60_BN_ok_453 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

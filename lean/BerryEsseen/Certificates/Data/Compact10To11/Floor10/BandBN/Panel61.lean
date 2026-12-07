module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_61 : SInt := ⟨false, 703282117810176655⟩
private def pu_BN_61 : SInt := ⟨false, 714811332856245126⟩
private def mu_BN_61 : SInt := ⟨false, 562337390004640798⟩

@[expose] def exp_BN_61 : DirectPanelExports1011 :=
  { dBoxHi := ⟨13273937, 10000000⟩, alInit := ⟨8097901, 10000000⟩, blInit := ⟨2672863, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨16048381, 10000000⟩, hPlusOut := ⟨7332501, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 3291149, 5000000⟩, fPlus := ⟨false, 7755617, 10000000⟩, fMinus := ⟨false, 7582951, 10000000⟩, qBudget := ⟨1348381, 2500000⟩ },
      { a := ⟨false, 3291319, 5000000⟩, fPlus := ⟨false, 7756087, 10000000⟩, fMinus := ⟨false, 3791709, 5000000⟩, qBudget := ⟨1348491, 2500000⟩ },
      { a := ⟨false, 1205687, 2000000⟩, fPlus := ⟨false, 7820243, 10000000⟩, fMinus := ⟨false, 7647207, 10000000⟩, qBudget := ⟨681753, 1250000⟩ }
    ] }

private def p61_BN_t_454 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk) (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p61_BN_ok_454 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_61 pu_BN_61 mu_BN_61 c0_BN cap_BN exp_BN_61 rootBox1011_BN p61_BN_t_454 = true := by
  prawitz_kernel_rfl

def entry_BN_61 : DirectPanelEntry1011 :=
  ⟨⟨61, 100⟩, ⟨31, 50⟩, .panel 8 4 exp_BN_61 none none false p61_BN_t_454⟩

theorem entry_BN_61_bounds : entry_BN_61.pL = ⟨61, 100⟩ ∧ entry_BN_61.pU = ⟨31, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_61_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_61 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p61_BN_ok_454 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

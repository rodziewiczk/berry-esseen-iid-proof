module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_62 : SInt := ⟨false, 714811332856245125⟩
private def pu_BN_62 : SInt := ⟨false, 726340547902313595⟩
private def mu_BN_62 : SInt := ⟨false, 559612469309723459⟩

@[expose] def exp_BN_62 : DirectPanelExports1011 :=
  { dBoxHi := ⟨13277239, 10000000⟩, alInit := ⟨8347857, 10000000⟩, blInit := ⟨1332067, 2500000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 768053, 5000000⟩,
    hMinusOut := ⟨16050669, 10000000⟩, hPlusOut := ⟨14645201, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 1642773, 2500000⟩, fPlus := ⟨false, 155053, 200000⟩, fMinus := ⟨false, 7582951, 10000000⟩, qBudget := ⟨5392397, 10000000⟩ },
      { a := ⟨false, 6571431, 10000000⟩, fPlus := ⟨false, 48457, 62500⟩, fMinus := ⟨false, 3791709, 5000000⟩, qBudget := ⟨5392837, 10000000⟩ },
      { a := ⟨false, 6017079, 10000000⟩, fPlus := ⟨false, 1954309, 2500000⟩, fMinus := ⟨false, 7647207, 10000000⟩, qBudget := ⟨5452897, 10000000⟩ }
    ] }

private def p62_BN_t_455 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk) (.split 2 ⟨true, 13, 80⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 13, 80⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p62_BN_ok_455 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_62 pu_BN_62 mu_BN_62 c0_BN cap_BN exp_BN_62 rootBox1011_BN p62_BN_t_455 = true := by
  prawitz_kernel_rfl

def entry_BN_62 : DirectPanelEntry1011 :=
  ⟨⟨31, 50⟩, ⟨63, 100⟩, .panel 8 4 exp_BN_62 none none false p62_BN_t_455⟩

theorem entry_BN_62_bounds : entry_BN_62.pL = ⟨31, 50⟩ ∧ entry_BN_62.pU = ⟨63, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_62_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_62 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p62_BN_ok_455 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

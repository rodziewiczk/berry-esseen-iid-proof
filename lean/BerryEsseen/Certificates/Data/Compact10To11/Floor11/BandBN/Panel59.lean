module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_59 : SInt := ⟨false, 680223687718039715⟩
private def pu_BN_59 : SInt := ⟨false, 691752902764108186⟩
private def mu_BN_59 : SInt := ⟨false, 567045194125098949⟩

@[expose] def exp_BN_59 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8768179, 10000000⟩, alInit := ⟨4912831, 5000000⟩, blInit := ⟨7678249, 10000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 768053, 10000000⟩,
    hMinusOut := ⟨10316377, 10000000⟩, hPlusOut := ⟨3058787, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 1262639, 2500000⟩, fPlus := ⟨false, 1343739, 2000000⟩, fMinus := ⟨false, 2754963, 5000000⟩, qBudget := ⟨5491307, 10000000⟩ },
      { a := ⟨false, 5050769, 10000000⟩, fPlus := ⟨false, 6719121, 10000000⟩, fMinus := ⟨false, 1102049, 2000000⟩, qBudget := ⟨5491747, 10000000⟩ },
      { a := ⟨false, 4419121, 10000000⟩, fPlus := ⟨false, 6777161, 10000000⟩, fMinus := ⟨false, 5553703, 10000000⟩, qBudget := ⟨5551807, 10000000⟩ }
    ] }

private def p59_BN_t_196 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk)) (.split 2 ⟨true, 13, 80⟩ .leafOk (.split 1 ⟨true, 307221, 4000000⟩ .leafOk .leafOk))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty))) (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty))))

private theorem p59_BN_ok_196 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_59 pu_BN_59 mu_BN_59 c0_BN cap_BN exp_BN_59 rootBox1011_BN p59_BN_t_196 = true := by
  prawitz_kernel_rfl

def entry_BN_59 : DirectPanelEntry1011 :=
  ⟨⟨59, 100⟩, ⟨3, 5⟩, .panel 8 4 exp_BN_59 none none false p59_BN_t_196⟩

theorem entry_BN_59_bounds : entry_BN_59.pL = ⟨59, 100⟩ ∧ entry_BN_59.pU = ⟨3, 5⟩ := ⟨rfl, rfl⟩

theorem entry_BN_59_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_59 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p59_BN_ok_196 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

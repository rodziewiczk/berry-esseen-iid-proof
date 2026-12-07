module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_59 : SInt := ⟨false, 680223687718039715⟩
private def pu_BN_59 : SInt := ⟨false, 691752902764108186⟩
private def mu_BN_59 : SInt := ⟨false, 567045194125098949⟩

@[expose] def exp_BN_59 : DirectPanelExports1011 :=
  { dBoxHi := ⟨8928557, 10000000⟩, alInit := ⟨9863647, 10000000⟩, blInit := ⟨4122147, 5000000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 768053, 10000000⟩,
    hMinusOut := ⟨4077659, 5000000⟩, hPlusOut := ⟨9970149, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 124771, 250000⟩, fPlus := ⟨false, 273889, 500000⟩, fMinus := ⟨false, 3993901, 10000000⟩, qBudget := ⟨1525397, 2500000⟩ },
      { a := ⟨false, 4991043, 10000000⟩, fPlus := ⟨false, 5478063, 10000000⟩, fMinus := ⟨false, 49927, 125000⟩, qBudget := ⟨1525507, 2500000⟩ },
      { a := ⟨false, 4404517, 10000000⟩, fPlus := ⟨false, 551673, 1000000⟩, fMinus := ⟨false, 2014701, 5000000⟩, qBudget := ⟨770261, 1250000⟩ }
    ] }

private def p59_BN_t_450 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty))))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 39, 160⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)))))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty))) .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p59_BN_ok_450 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_59 pu_BN_59 mu_BN_59 c0_BN cap_BN exp_BN_59 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p59_BN_t_450 = true := by
  prawitz_kernel_rfl

private def p59_BN_t_451 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) .leafOk) .leafEmpty)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk) (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty .leafEmpty)))

private theorem p59_BN_ok_451 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_59 pu_BN_59 mu_BN_59 c0_BN cap_BN exp_BN_59 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p59_BN_t_451 = true := by
  prawitz_kernel_rfl

private def p59_BN_t_452 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p59_BN_t_450 p59_BN_t_451

private theorem p59_BN_ok_452 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_59 pu_BN_59 mu_BN_59 c0_BN cap_BN exp_BN_59 rootBox1011_BN p59_BN_t_452 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p59_BN_ok_450 p59_BN_ok_451

def entry_BN_59 : DirectPanelEntry1011 :=
  ⟨⟨59, 100⟩, ⟨3, 5⟩, .panel 8 4 exp_BN_59 none none false p59_BN_t_452⟩

theorem entry_BN_59_bounds : entry_BN_59.pL = ⟨59, 100⟩ ∧ entry_BN_59.pU = ⟨3, 5⟩ := ⟨rfl, rfl⟩

theorem entry_BN_59_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_59 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p59_BN_ok_452 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end

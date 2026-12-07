module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_47 : SInt := ⟨false, 541873107165218078⟩
private def pu_B0_47 : SInt := ⟨false, 553402322211286549⟩
private def mu_B0_47 : SInt := ⟨false, 575999399086418321⟩

@[expose] def exp_B0_47 : DirectPanelExports1011 :=
  { dBoxHi := ⟨4695053, 5000000⟩, alInit := ⟨6577309, 10000000⟩, blInit := ⟨9177847, 10000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 79143, 2500000⟩, bOutHi := ⟨false, 474857, 2500000⟩,
    hMinusOut := ⟨12506329, 10000000⟩, hPlusOut := ⟨1979227, 2000000⟩,
    boxQuads := [
      { a := ⟨false, 613913, 1000000⟩, fPlus := ⟨false, 1554571, 5000000⟩, fMinus := ⟨false, 4503377, 10000000⟩, qBudget := ⟨5826721, 10000000⟩ },
      { a := ⟨false, 3069733, 5000000⟩, fPlus := ⟨false, 1554613, 5000000⟩, fMinus := ⟨false, 4503677, 10000000⟩, qBudget := ⟨2913563, 5000000⟩ },
      { a := ⟨false, 641447, 1250000⟩, fPlus := ⟨false, 625619, 2000000⟩, fMinus := ⟨false, 4571673, 10000000⟩, qBudget := ⟨5909159, 10000000⟩ }
    ] }

private def p47_B0_t_187 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))))

private theorem p47_B0_ok_187 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_187 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_188 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_188 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_188 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_189 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty)) .leafEmpty))))))

private theorem p47_B0_ok_189 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_189 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_190 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p47_B0_ok_190 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_190 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_191 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))))

private theorem p47_B0_ok_191 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_191 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_192 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty))))))

private theorem p47_B0_ok_192 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_192 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_193 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_191 p47_B0_t_192

private theorem p47_B0_ok_193 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_193 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_191 p47_B0_ok_192

private def p47_B0_t_194 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p47_B0_t_190 p47_B0_t_193

private theorem p47_B0_ok_194 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_194 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_190 p47_B0_ok_193

private def p47_B0_t_195 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p47_B0_t_189 p47_B0_t_194

private theorem p47_B0_ok_195 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_195 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_189 p47_B0_ok_194

private def p47_B0_t_196 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p47_B0_t_188 p47_B0_t_195

private theorem p47_B0_ok_196 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_196 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_188 p47_B0_ok_195

private def p47_B0_t_197 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p47_B0_t_187 p47_B0_t_196

private theorem p47_B0_ok_197 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_197 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_187 p47_B0_ok_196

private def p47_B0_t_198 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_198 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_198 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_199 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)))) .leafEmpty)))

private theorem p47_B0_ok_199 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_199 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_200 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_200 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_200 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_201 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty)

private theorem p47_B0_ok_201 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_201 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_202 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty)

private theorem p47_B0_ok_202 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_202 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_203 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_201 p47_B0_t_202

private theorem p47_B0_ok_203 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_203 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_201 p47_B0_ok_202

private def p47_B0_t_204 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p47_B0_t_200 p47_B0_t_203

private theorem p47_B0_ok_204 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_204 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_200 p47_B0_ok_203

private def p47_B0_t_205 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p47_B0_t_199 p47_B0_t_204

private theorem p47_B0_ok_205 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_205 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_199 p47_B0_ok_204

private def p47_B0_t_206 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_206 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_206 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_207 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p47_B0_t_205 p47_B0_t_206

private theorem p47_B0_ok_207 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_207 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_205 p47_B0_ok_206

private def p47_B0_t_208 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p47_B0_t_198 p47_B0_t_207

private theorem p47_B0_ok_208 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_208 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_198 p47_B0_ok_207

private def p47_B0_t_209 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p47_B0_t_197 p47_B0_t_208

private theorem p47_B0_ok_209 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_209 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_197 p47_B0_ok_208

private def p47_B0_t_210 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_210 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_210 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_211 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p47_B0_ok_211 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_211 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_212 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) .leafEmpty) .leafEmpty))) .leafEmpty)

private theorem p47_B0_ok_212 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_212 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_213 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p47_B0_t_211 p47_B0_t_212

private theorem p47_B0_ok_213 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_213 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_211 p47_B0_ok_212

private def p47_B0_t_214 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p47_B0_t_210 p47_B0_t_213

private theorem p47_B0_ok_214 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_214 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_210 p47_B0_ok_213

private def p47_B0_t_215 : FiniteInitTree4 :=
  .leafEmpty

private theorem p47_B0_ok_215 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_215 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_216 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p47_B0_t_214 p47_B0_t_215

private theorem p47_B0_ok_216 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_216 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_214 p47_B0_ok_215

private def p47_B0_t_217 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafOk))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafOk)))) .leafEmpty)

private theorem p47_B0_ok_217 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_217 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_218 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_218 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_218 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_219 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_219 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_219 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_220 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p47_B0_t_218 p47_B0_t_219

private theorem p47_B0_ok_220 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_220 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_218 p47_B0_ok_219

private def p47_B0_t_221 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p47_B0_ok_221 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_221 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_222 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_220 p47_B0_t_221

private theorem p47_B0_ok_222 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_222 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_220 p47_B0_ok_221

private def p47_B0_t_223 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_217 p47_B0_t_222

private theorem p47_B0_ok_223 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_223 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_217 p47_B0_ok_222

private def p47_B0_t_224 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)

private theorem p47_B0_ok_224 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_224 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_225 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) .leafEmpty)

private theorem p47_B0_ok_225 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_225 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_226 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk))))))

private theorem p47_B0_ok_226 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_226 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_227 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_225 p47_B0_t_226

private theorem p47_B0_ok_227 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_227 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_225 p47_B0_ok_226

private def p47_B0_t_228 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_224 p47_B0_t_227

private theorem p47_B0_ok_228 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_228 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_224 p47_B0_ok_227

private def p47_B0_t_229 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p47_B0_t_223 p47_B0_t_228

private theorem p47_B0_ok_229 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_229 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_223 p47_B0_ok_228

private def p47_B0_t_230 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_230 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_230 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_231 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_231 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_231 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_232 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p47_B0_t_230 p47_B0_t_231

private theorem p47_B0_ok_232 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_232 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_230 p47_B0_ok_231

private def p47_B0_t_233 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p47_B0_ok_233 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_233 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_234 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_232 p47_B0_t_233

private theorem p47_B0_ok_234 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_234 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_232 p47_B0_ok_233

private def p47_B0_t_235 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_235 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_235 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_236 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_236 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_236 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_237 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p47_B0_t_235 p47_B0_t_236

private theorem p47_B0_ok_237 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_237 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_235 p47_B0_ok_236

private def p47_B0_t_238 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem p47_B0_ok_238 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_238 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_239 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_237 p47_B0_t_238

private theorem p47_B0_ok_239 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_239 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_237 p47_B0_ok_238

private def p47_B0_t_240 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_234 p47_B0_t_239

private theorem p47_B0_ok_240 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_240 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_234 p47_B0_ok_239

private def p47_B0_t_241 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafOk)))) .leafEmpty)

private theorem p47_B0_ok_241 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_241 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_242 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk))))))

private theorem p47_B0_ok_242 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_242 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_243 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_241 p47_B0_t_242

private theorem p47_B0_ok_243 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_243 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_241 p47_B0_ok_242

private def p47_B0_t_244 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))))

private theorem p47_B0_ok_244 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_244 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_245 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))

private theorem p47_B0_ok_245 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_245 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_246 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p47_B0_ok_246 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_246 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_247 : FiniteInitTree4 := .split 2 ⟨false, 789, 4000⟩ p47_B0_t_245 p47_B0_t_246

private theorem p47_B0_ok_247 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_247 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 789, 4000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 789, 4000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_245 p47_B0_ok_246

private def p47_B0_t_248 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p47_B0_t_244 p47_B0_t_247

private theorem p47_B0_ok_248 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_248 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_244 p47_B0_ok_247

private def p47_B0_t_249 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p47_B0_t_243 p47_B0_t_248

private theorem p47_B0_ok_249 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_249 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_243 p47_B0_ok_248

private def p47_B0_t_250 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p47_B0_t_240 p47_B0_t_249

private theorem p47_B0_ok_250 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_250 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_240 p47_B0_ok_249

private def p47_B0_t_251 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p47_B0_t_229 p47_B0_t_250

private theorem p47_B0_ok_251 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_251 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_229 p47_B0_ok_250

private def p47_B0_t_252 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 1841, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty)) .leafEmpty)) .leafEmpty)) .leafEmpty))))

private theorem p47_B0_ok_252 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_252 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_253 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p47_B0_t_251 p47_B0_t_252

private theorem p47_B0_ok_253 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_253 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_251 p47_B0_ok_252

private def p47_B0_t_254 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))) .leafEmpty))) .leafEmpty))

private theorem p47_B0_ok_254 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_254 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_255 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 2367, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem p47_B0_ok_255 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p47_B0_t_255 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_256 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2367, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ (.split 2 ⟨false, 2893, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)) .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem p47_B0_ok_256 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p47_B0_t_256 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_257 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p47_B0_t_255 p47_B0_t_256

private theorem p47_B0_ok_257 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_257 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_255 p47_B0_ok_256

private def p47_B0_t_258 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p47_B0_t_254 p47_B0_t_257

private theorem p47_B0_ok_258 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_258 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_254 p47_B0_ok_257

private def p47_B0_t_259 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p47_B0_t_253 p47_B0_t_258

private theorem p47_B0_ok_259 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_259 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_253 p47_B0_ok_258

private def p47_B0_t_260 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p47_B0_t_216 p47_B0_t_259

private theorem p47_B0_ok_260 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_260 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_216 p47_B0_ok_259

private def p47_B0_t_261 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p47_B0_t_209 p47_B0_t_260

private theorem p47_B0_ok_261 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 rootBox1011_B0 p47_B0_t_261 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_209 p47_B0_ok_260

def entry_B0_47 : DirectPanelEntry1011 :=
  ⟨⟨47, 100⟩, ⟨12, 25⟩, .panel 8 4 exp_B0_47 (some 72) (some 80) false p47_B0_t_261⟩

theorem entry_B0_47_bounds : entry_B0_47.pL = ⟨47, 100⟩ ∧ entry_B0_47.pU = ⟨12, 25⟩ := ⟨rfl, rfl⟩

theorem entry_B0_47_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_47 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p47_B0_ok_261 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end

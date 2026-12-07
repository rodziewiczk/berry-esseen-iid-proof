module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 5301. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5249 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_5249 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5249 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5249 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5249 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5250 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5250 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5250 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5250 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5250 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5251 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5251 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5251 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5251 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5251 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5252 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5250 ft_BN_5251

theorem fok_BN_5252 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5252 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5250 fok_BN_5251

theorem fxok_BN_5252 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5252 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5250 fxok_BN_5251

@[expose] def ft_BN_5253 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ .leafOk (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5253 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5253 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5253 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5253 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5254 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_5254 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5254 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5254 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5254 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5255 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 34101531, 128000000⟩ (.split 2 ⟨false, 1081, 2048⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_5255 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5255 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5255 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5255 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5256 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5254 ft_BN_5255

theorem fok_BN_5256 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5256 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5254 fok_BN_5255

theorem fxok_BN_5256 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5256 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5254 fxok_BN_5255

@[expose] def ft_BN_5257 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5253 ft_BN_5256

theorem fok_BN_5257 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5257 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5253 fok_BN_5256

theorem fxok_BN_5257 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5257 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5253 fxok_BN_5256

@[expose] def ft_BN_5258 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5252 ft_BN_5257

theorem fok_BN_5258 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5258 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5252 fok_BN_5257

theorem fxok_BN_5258 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5258 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5252 fxok_BN_5257

@[expose] def ft_BN_5259 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_5259 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5259 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5259 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5259 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5260 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)

theorem fok_BN_5260 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5260 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5260 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5260 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5261 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5261 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5261 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5261 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5261 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5262 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk (.split 2 ⟨false, 5497, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_5262 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5262 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5262 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5262 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5263 : FiniteInitTree4 := .split 2 ⟨false, 2737, 5120⟩ ft_BN_5261 ft_BN_5262

theorem fok_BN_5263 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5263 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5261 fok_BN_5262

theorem fxok_BN_5263 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5263 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5261 fxok_BN_5262

@[expose] def ft_BN_5264 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5260 ft_BN_5263

theorem fok_BN_5264 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5264 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5260 fok_BN_5263

theorem fxok_BN_5264 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5264 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5260 fxok_BN_5263

@[expose] def ft_BN_5265 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5259 ft_BN_5264

theorem fok_BN_5265 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5265 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5259 fok_BN_5264

theorem fxok_BN_5265 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5265 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5259 fxok_BN_5264

@[expose] def ft_BN_5266 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)

theorem fok_BN_5266 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5266 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5266 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5266 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5267 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5267 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5267 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5267 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5267 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5268 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_5268 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5268 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5268 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5268 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5269 : FiniteInitTree4 := .split 2 ⟨false, 2737, 5120⟩ ft_BN_5267 ft_BN_5268

theorem fok_BN_5269 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5269 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5267 fok_BN_5268

theorem fxok_BN_5269 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5269 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5267 fxok_BN_5268

@[expose] def ft_BN_5270 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5266 ft_BN_5269

theorem fok_BN_5270 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5270 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5266 fok_BN_5269

theorem fxok_BN_5270 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5270 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5266 fxok_BN_5269

@[expose] def ft_BN_5271 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)

theorem fok_BN_5271 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5271 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5271 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5271 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5272 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5272 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5272 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5272 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5272 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5273 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_5273 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5273 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5273 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5273 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5274 : FiniteInitTree4 := .split 2 ⟨false, 2737, 5120⟩ ft_BN_5272 ft_BN_5273

theorem fok_BN_5274 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5274 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5272 fok_BN_5273

theorem fxok_BN_5274 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5274 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5272 fxok_BN_5273

@[expose] def ft_BN_5275 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5271 ft_BN_5274

theorem fok_BN_5275 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5275 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5271 fok_BN_5274

theorem fxok_BN_5275 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5275 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5271 fxok_BN_5274

@[expose] def ft_BN_5276 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5270 ft_BN_5275

theorem fok_BN_5276 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5276 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5270 fok_BN_5275

theorem fxok_BN_5276 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5276 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5270 fxok_BN_5275

@[expose] def ft_BN_5277 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5265 ft_BN_5276

theorem fok_BN_5277 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5277 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5265 fok_BN_5276

theorem fxok_BN_5277 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5277 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5265 fxok_BN_5276

@[expose] def ft_BN_5278 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_5258 ft_BN_5277

theorem fok_BN_5278 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5278 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5258 fok_BN_5277

theorem fxok_BN_5278 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5278 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5258 fxok_BN_5277

@[expose] def ft_BN_5279 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_5249 ft_BN_5278

theorem fok_BN_5279 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5279 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5249 fok_BN_5278

theorem fxok_BN_5279 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5279 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5249 fxok_BN_5278

@[expose] def ft_BN_5280 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5280 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5280 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5280 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5280 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5281 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)))

theorem fok_BN_5281 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5281 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5281 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5281 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5282 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk)))) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)))

theorem fok_BN_5282 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5282 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5282 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5282 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5283 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5281 ft_BN_5282

theorem fok_BN_5283 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5283 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5281 fok_BN_5282

theorem fxok_BN_5283 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5283 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5281 fxok_BN_5282

@[expose] def ft_BN_5284 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5284 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5284 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5284 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5284 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5285 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_5285 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5285 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5285 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5285 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5286 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk (.split 2 ⟨false, 5497, 10240⟩ .leafEmpty .leafOk)) .leafOk) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk (.split 2 ⟨false, 5497, 10240⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_5286 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5286 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5286 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5286 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5287 : FiniteInitTree4 := .split 2 ⟨false, 2737, 5120⟩ ft_BN_5285 ft_BN_5286

theorem fok_BN_5287 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5287 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5285 fok_BN_5286

theorem fxok_BN_5287 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5287 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5285 fxok_BN_5286

@[expose] def ft_BN_5288 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5284 ft_BN_5287

theorem fok_BN_5288 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5288 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5284 fok_BN_5287

theorem fxok_BN_5288 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5288 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5284 fxok_BN_5287

@[expose] def ft_BN_5289 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5289 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5289 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5289 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5289 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5290 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5288 ft_BN_5289

theorem fok_BN_5290 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5290 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5288 fok_BN_5289

theorem fxok_BN_5290 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5290 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5288 fxok_BN_5289

@[expose] def ft_BN_5291 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5291 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5291 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5291 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5291 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5292 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk (.split 2 ⟨false, 5451, 10240⟩ .leafEmpty .leafOk)) .leafOk))

theorem fok_BN_5292 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5292 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5292 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5292 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5293 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_5293 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5293 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5293 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5293 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5294 : FiniteInitTree4 := .split 2 ⟨false, 2737, 5120⟩ ft_BN_5292 ft_BN_5293

theorem fok_BN_5294 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5294 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5292 fok_BN_5293

theorem fxok_BN_5294 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5294 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 2737, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 2737, 5120⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5292 fxok_BN_5293

@[expose] def ft_BN_5295 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_5291 ft_BN_5294

theorem fok_BN_5295 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5295 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5291 fok_BN_5294

theorem fxok_BN_5295 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5295 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5291 fxok_BN_5294

@[expose] def ft_BN_5296 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5296 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5296 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5296 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5296 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5297 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5295 ft_BN_5296

theorem fok_BN_5297 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5297 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5295 fok_BN_5296

theorem fxok_BN_5297 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5297 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5295 fxok_BN_5296

@[expose] def ft_BN_5298 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5290 ft_BN_5297

theorem fok_BN_5298 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5298 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5290 fok_BN_5297

theorem fxok_BN_5298 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5298 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5290 fxok_BN_5297

@[expose] def ft_BN_5299 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_5283 ft_BN_5298

theorem fok_BN_5299 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5299 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5283 fok_BN_5298

theorem fxok_BN_5299 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5299 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5283 fxok_BN_5298

@[expose] def ft_BN_5300 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_5280 ft_BN_5299

theorem fok_BN_5300 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5300 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5280 fok_BN_5299

theorem fxok_BN_5300 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5300 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5280 fxok_BN_5299

@[expose] def ft_BN_5301 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_5279 ft_BN_5300

theorem fok_BN_5301 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5301 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5279 fok_BN_5300

theorem fxok_BN_5301 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5301 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5279 fxok_BN_5300

end BerryEsseen.Data.Finite12To14.Floor12

end

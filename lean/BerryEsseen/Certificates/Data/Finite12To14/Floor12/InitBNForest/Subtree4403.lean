module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4403. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4327 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) .leafOk) (.split 0 ⟨false, 361, 320⟩ .leafOk (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_4327 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4327 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4327 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4327 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4328 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) .leafOk))

theorem fok_BN_4328 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4328 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4328 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4328 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4329 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4327 ft_BN_4328

theorem fok_BN_4329 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4329 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4327 fok_BN_4328

theorem fxok_BN_4329 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4329 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4327 fxok_BN_4328

@[expose] def ft_BN_4330 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4330 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4330 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4330 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4330 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4331 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4329 ft_BN_4330

theorem fok_BN_4331 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4331 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4329 fok_BN_4330

theorem fxok_BN_4331 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4331 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4329 fxok_BN_4330

@[expose] def ft_BN_4332 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafOk (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4332 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4332 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4332 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4332 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4333 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4331 ft_BN_4332

theorem fok_BN_4333 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4333 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4331 fok_BN_4332

theorem fxok_BN_4333 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4333 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4331 fxok_BN_4332

@[expose] def ft_BN_4334 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4334 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4334 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4334 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4334 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4335 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_4335 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4335 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4335 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4335 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4336 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_4336 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4336 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4336 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4336 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4337 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4335 ft_BN_4336

theorem fok_BN_4337 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4337 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4335 fok_BN_4336

theorem fxok_BN_4337 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4337 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4335 fxok_BN_4336

@[expose] def ft_BN_4338 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4334 ft_BN_4337

theorem fok_BN_4338 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4338 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4334 fok_BN_4337

theorem fxok_BN_4338 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4338 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4334 fxok_BN_4337

@[expose] def ft_BN_4339 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) .leafOk) (.split 0 ⟨false, 361, 320⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) .leafOk))))

theorem fok_BN_4339 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4339 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4339 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4339 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4340 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4338 ft_BN_4339

theorem fok_BN_4340 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4340 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4338 fok_BN_4339

theorem fxok_BN_4340 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4340 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4338 fxok_BN_4339

@[expose] def ft_BN_4341 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafEmpty)

theorem fok_BN_4341 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4341 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4341 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4341 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4342 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 14989121, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_4342 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4342 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4342 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4342 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4343 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4341 ft_BN_4342

theorem fok_BN_4343 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4343 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4341 fok_BN_4342

theorem fxok_BN_4343 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4343 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4341 fxok_BN_4342

@[expose] def ft_BN_4344 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk))

theorem fok_BN_4344 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4344 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4344 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4344 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4345 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4343 ft_BN_4344

theorem fok_BN_4345 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4345 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4343 fok_BN_4344

theorem fxok_BN_4345 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4345 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4343 fxok_BN_4344

@[expose] def ft_BN_4346 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4340 ft_BN_4345

theorem fok_BN_4346 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4346 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4340 fok_BN_4345

theorem fxok_BN_4346 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4346 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4340 fxok_BN_4345

@[expose] def ft_BN_4347 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4333 ft_BN_4346

theorem fok_BN_4347 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4347 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4333 fok_BN_4346

theorem fxok_BN_4347 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4347 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4333 fxok_BN_4346

@[expose] def ft_BN_4348 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

theorem fok_BN_4348 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4348 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4348 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4348 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4349 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_4349 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4349 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4349 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4349 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4350 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) .leafOk) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4350 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4350 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4350 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4350 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4351 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4351 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4351 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4351 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4351 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4352 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4350 ft_BN_4351

theorem fok_BN_4352 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4352 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4350 fok_BN_4351

theorem fxok_BN_4352 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4352 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4350 fxok_BN_4351

@[expose] def ft_BN_4353 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4349 ft_BN_4352

theorem fok_BN_4353 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4353 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4349 fok_BN_4352

theorem fxok_BN_4353 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4353 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4349 fxok_BN_4352

@[expose] def ft_BN_4354 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4348 ft_BN_4353

theorem fok_BN_4354 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4354 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4348 fok_BN_4353

theorem fxok_BN_4354 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4354 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4348 fxok_BN_4353

@[expose] def ft_BN_4355 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4347 ft_BN_4354

theorem fok_BN_4355 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4355 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4347 fok_BN_4354

theorem fxok_BN_4355 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4355 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4347 fxok_BN_4354

@[expose] def ft_BN_4356 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4356 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4356 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4356 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4356 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4357 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4357 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4357 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4357 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4357 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4358 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 607391, 1280000⟩ .leafOk .leafOk))))

theorem fok_BN_4358 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4358 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4358 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4358 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4359 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4357 ft_BN_4358

theorem fok_BN_4359 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4359 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4357 fok_BN_4358

theorem fxok_BN_4359 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4359 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4357 fxok_BN_4358

@[expose] def ft_BN_4360 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4356 ft_BN_4359

theorem fok_BN_4360 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4360 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4356 fok_BN_4359

theorem fxok_BN_4360 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4360 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4356 fxok_BN_4359

@[expose] def ft_BN_4361 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_4361 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4361 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4361 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4361 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4362 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1357, 2560⟩ .leafOk (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk)) .leafOk)))

theorem fok_BN_4362 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4362 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4362 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4362 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4363 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4361 ft_BN_4362

theorem fok_BN_4363 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4363 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4361 fok_BN_4362

theorem fxok_BN_4363 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4363 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4361 fxok_BN_4362

@[expose] def ft_BN_4364 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4360 ft_BN_4363

theorem fok_BN_4364 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4364 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4360 fok_BN_4363

theorem fxok_BN_4364 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4364 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4360 fxok_BN_4363

@[expose] def ft_BN_4365 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4365 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4365 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4365 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4365 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4366 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_4366 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4366 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4366 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4366 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4367 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4367 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4367 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4367 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4367 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4368 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_4366 ft_BN_4367

theorem fok_BN_4368 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4368 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4366 fok_BN_4367

theorem fxok_BN_4368 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4368 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4366 fxok_BN_4367

@[expose] def ft_BN_4369 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4369 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4369 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4369 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4369 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4370 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4368 ft_BN_4369

theorem fok_BN_4370 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4370 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4368 fok_BN_4369

theorem fxok_BN_4370 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4370 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4368 fxok_BN_4369

@[expose] def ft_BN_4371 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4365 ft_BN_4370

theorem fok_BN_4371 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4371 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4365 fok_BN_4370

theorem fxok_BN_4371 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4371 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4365 fxok_BN_4370

@[expose] def ft_BN_4372 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_4372 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4372 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4372 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4372 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4373 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4373 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4373 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4373 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4373 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4374 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_4372 ft_BN_4373

theorem fok_BN_4374 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4374 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4372 fok_BN_4373

theorem fxok_BN_4374 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4374 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4372 fxok_BN_4373

@[expose] def ft_BN_4375 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4375 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4375 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4375 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4375 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4376 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4374 ft_BN_4375

theorem fok_BN_4376 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4376 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4374 fok_BN_4375

theorem fxok_BN_4376 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4376 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4374 fxok_BN_4375

@[expose] def ft_BN_4377 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_4377 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4377 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4377 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4377 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4378 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafEmpty .leafOk))))

theorem fok_BN_4378 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4378 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4378 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4378 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4379 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_4377 ft_BN_4378

theorem fok_BN_4379 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4379 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4377 fok_BN_4378

theorem fxok_BN_4379 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4379 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4377 fxok_BN_4378

@[expose] def ft_BN_4380 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4380 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4380 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4380 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4380 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4381 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4379 ft_BN_4380

theorem fok_BN_4381 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4381 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4379 fok_BN_4380

theorem fxok_BN_4381 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4381 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4379 fxok_BN_4380

@[expose] def ft_BN_4382 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4376 ft_BN_4381

theorem fok_BN_4382 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4382 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4376 fok_BN_4381

theorem fxok_BN_4382 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4382 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4376 fxok_BN_4381

@[expose] def ft_BN_4383 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4371 ft_BN_4382

theorem fok_BN_4383 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4383 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4371 fok_BN_4382

theorem fxok_BN_4383 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4383 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4371 fxok_BN_4382

@[expose] def ft_BN_4384 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4384 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4384 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4384 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4384 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4385 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_4385 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4385 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4385 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4385 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4386 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk)

theorem fok_BN_4386 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4386 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4386 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4386 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4387 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4385 ft_BN_4386

theorem fok_BN_4387 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4387 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4385 fok_BN_4386

theorem fxok_BN_4387 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4387 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4385 fxok_BN_4386

@[expose] def ft_BN_4388 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_4388 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4388 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4388 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4388 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4389 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4387 ft_BN_4388

theorem fok_BN_4389 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4389 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4387 fok_BN_4388

theorem fxok_BN_4389 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4389 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4387 fxok_BN_4388

@[expose] def ft_BN_4390 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4384 ft_BN_4389

theorem fok_BN_4390 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4390 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4384 fok_BN_4389

theorem fxok_BN_4390 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4390 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4384 fxok_BN_4389

@[expose] def ft_BN_4391 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk))

theorem fok_BN_4391 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4391 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4391 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4391 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4392 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_4392 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4392 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4392 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4392 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4393 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4391 ft_BN_4392

theorem fok_BN_4393 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4393 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4391 fok_BN_4392

theorem fxok_BN_4393 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4393 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4391 fxok_BN_4392

@[expose] def ft_BN_4394 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk))

theorem fok_BN_4394 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4394 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4394 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4394 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4395 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty (.split 0 ⟨false, 727, 640⟩ .leafEmpty .leafOk)) .leafEmpty)))

theorem fok_BN_4395 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4395 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4395 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4395 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4396 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_4396 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4396 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4396 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4396 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4397 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4395 ft_BN_4396

theorem fok_BN_4397 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4397 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4395 fok_BN_4396

theorem fxok_BN_4397 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4397 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4395 fxok_BN_4396

@[expose] def ft_BN_4398 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4394 ft_BN_4397

theorem fok_BN_4398 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4398 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4394 fok_BN_4397

theorem fxok_BN_4398 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4398 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4394 fxok_BN_4397

@[expose] def ft_BN_4399 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4393 ft_BN_4398

theorem fok_BN_4399 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4399 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4393 fok_BN_4398

theorem fxok_BN_4399 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4399 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4393 fxok_BN_4398

@[expose] def ft_BN_4400 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4390 ft_BN_4399

theorem fok_BN_4400 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4400 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4390 fok_BN_4399

theorem fxok_BN_4400 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4400 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4390 fxok_BN_4399

@[expose] def ft_BN_4401 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4383 ft_BN_4400

theorem fok_BN_4401 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4401 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4383 fok_BN_4400

theorem fxok_BN_4401 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4401 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4383 fxok_BN_4400

@[expose] def ft_BN_4402 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4364 ft_BN_4401

theorem fok_BN_4402 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4402 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4364 fok_BN_4401

theorem fxok_BN_4402 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4402 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4364 fxok_BN_4401

@[expose] def ft_BN_4403 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_4355 ft_BN_4402

theorem fok_BN_4403 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4403 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4355 fok_BN_4402

theorem fxok_BN_4403 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4403 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4355 fxok_BN_4402

end BerryEsseen.Data.Finite12To14.Floor12

end

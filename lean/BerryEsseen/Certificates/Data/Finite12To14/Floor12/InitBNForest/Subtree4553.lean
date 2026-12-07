module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4553. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4511 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) .leafOk) .leafOk)

theorem fok_BN_4511 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4511 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4511 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4511 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4512 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_4512 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4512 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4512 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4512 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4513 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4511 ft_BN_4512

theorem fok_BN_4513 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4513 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4511 fok_BN_4512

theorem fxok_BN_4513 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4513 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4511 fxok_BN_4512

@[expose] def ft_BN_4514 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_4514 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4514 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4514 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4514 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4515 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4515 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4515 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4515 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4515 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4516 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4514 ft_BN_4515

theorem fok_BN_4516 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4516 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4514 fok_BN_4515

theorem fxok_BN_4516 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4516 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4514 fxok_BN_4515

@[expose] def ft_BN_4517 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4513 ft_BN_4516

theorem fok_BN_4517 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4517 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4513 fok_BN_4516

theorem fxok_BN_4517 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4517 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4513 fxok_BN_4516

@[expose] def ft_BN_4518 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4518 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4518 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4518 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4518 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4519 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4519 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4519 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4519 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4519 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4520 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4520 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4520 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4520 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4520 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4521 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4519 ft_BN_4520

theorem fok_BN_4521 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4521 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4519 fok_BN_4520

theorem fxok_BN_4521 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4521 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4519 fxok_BN_4520

@[expose] def ft_BN_4522 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))

theorem fok_BN_4522 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4522 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4522 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4522 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4523 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6041301, 12800000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6041301, 12800000⟩ (.split 1 ⟨false, 31029321, 128000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_4523 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4523 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4523 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4523 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4524 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4522 ft_BN_4523

theorem fok_BN_4524 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4524 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4522 fok_BN_4523

theorem fxok_BN_4524 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4524 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4522 fxok_BN_4523

@[expose] def ft_BN_4525 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_4521 ft_BN_4524

theorem fok_BN_4525 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4525 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4521 fok_BN_4524

theorem fxok_BN_4525 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4525 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4521 fxok_BN_4524

@[expose] def ft_BN_4526 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4518 ft_BN_4525

theorem fok_BN_4526 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4526 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4518 fok_BN_4525

theorem fxok_BN_4526 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4526 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4518 fxok_BN_4525

@[expose] def ft_BN_4527 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4527 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4527 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4527 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4527 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4528 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2599, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30336941, 64000000⟩ .leafOk .leafOk)))) .leafOk))

theorem fok_BN_4528 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4528 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4528 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4528 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4529 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)) .leafOk) .leafOk)

theorem fok_BN_4529 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4529 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4529 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4529 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4530 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_4528 ft_BN_4529

theorem fok_BN_4530 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4530 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4528 fok_BN_4529

theorem fxok_BN_4530 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4530 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4528 fxok_BN_4529

@[expose] def ft_BN_4531 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4527 ft_BN_4530

theorem fok_BN_4531 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4531 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4527 fok_BN_4530

theorem fxok_BN_4531 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4531 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4527 fxok_BN_4530

@[expose] def ft_BN_4532 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4526 ft_BN_4531

theorem fok_BN_4532 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4532 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4526 fok_BN_4531

theorem fxok_BN_4532 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4532 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4526 fxok_BN_4531

@[expose] def ft_BN_4533 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4517 ft_BN_4532

theorem fok_BN_4533 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4533 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4517 fok_BN_4532

theorem fxok_BN_4533 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4533 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4517 fxok_BN_4532

@[expose] def ft_BN_4534 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_4534 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4534 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4534 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4534 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4535 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_4535 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4535 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4535 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4535 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4536 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_4536 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4536 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4536 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4536 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4537 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4535 ft_BN_4536

theorem fok_BN_4537 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4537 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4535 fok_BN_4536

theorem fxok_BN_4537 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4537 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4535 fxok_BN_4536

@[expose] def ft_BN_4538 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4534 ft_BN_4537

theorem fok_BN_4538 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4538 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4534 fok_BN_4537

theorem fxok_BN_4538 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4538 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4534 fxok_BN_4537

@[expose] def ft_BN_4539 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_4539 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4539 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4539 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4539 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4540 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4538 ft_BN_4539

theorem fok_BN_4540 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4540 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4538 fok_BN_4539

theorem fxok_BN_4540 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4540 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4538 fxok_BN_4539

@[expose] def ft_BN_4541 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4541 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4541 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4541 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4541 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4542 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4542 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4542 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4542 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4542 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4543 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30271723, 64000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30271723, 64000000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) .leafOk)))))

theorem fok_BN_4543 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4543 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4543 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4543 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4544 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4542 ft_BN_4543

theorem fok_BN_4544 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4544 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4542 fok_BN_4543

theorem fxok_BN_4544 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4544 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4542 fxok_BN_4543

@[expose] def ft_BN_4545 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4545 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4545 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4545 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4545 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4546 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6041301, 12800000⟩ .leafOk (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6041301, 12800000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) .leafOk)))) .leafOk)

theorem fok_BN_4546 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4546 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4546 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4546 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4547 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4545 ft_BN_4546

theorem fok_BN_4547 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4547 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4545 fok_BN_4546

theorem fxok_BN_4547 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4547 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4545 fxok_BN_4546

@[expose] def ft_BN_4548 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4544 ft_BN_4547

theorem fok_BN_4548 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4548 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4544 fok_BN_4547

theorem fxok_BN_4548 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4548 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4544 fxok_BN_4547

@[expose] def ft_BN_4549 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_4541 ft_BN_4548

theorem fok_BN_4549 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4549 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4541 fok_BN_4548

theorem fxok_BN_4549 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4549 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4541 fxok_BN_4548

@[expose] def ft_BN_4550 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 607391, 1280000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk))

theorem fok_BN_4550 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4550 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4550 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4550 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4551 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4549 ft_BN_4550

theorem fok_BN_4551 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4551 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4549 fok_BN_4550

theorem fxok_BN_4551 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4551 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4549 fxok_BN_4550

@[expose] def ft_BN_4552 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4540 ft_BN_4551

theorem fok_BN_4552 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4552 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4540 fok_BN_4551

theorem fxok_BN_4552 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4552 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4540 fxok_BN_4551

@[expose] def ft_BN_4553 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4533 ft_BN_4552

theorem fok_BN_4553 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4553 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4533 fok_BN_4552

theorem fxok_BN_4553 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4553 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4533 fxok_BN_4552

end BerryEsseen.Data.Finite12To14.Floor12

end

module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4708. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4644 : FiniteInitTree4 :=
  (.split 2 ⟨false, 713, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1403, 2560⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4644 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4644 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4644 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4644 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4645 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4645 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4645 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4645 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4645 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4646 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_4646 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4646 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4646 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4646 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4647 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafEmpty))))

theorem fok_BN_4647 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4647 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4647 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4647 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4648 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4646 ft_BN_4647

theorem fok_BN_4648 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4648 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4646 fok_BN_4647

theorem fxok_BN_4648 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4648 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4646 fxok_BN_4647

@[expose] def ft_BN_4649 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4649 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4649 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4649 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4649 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4650 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4648 ft_BN_4649

theorem fok_BN_4650 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4650 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4648 fok_BN_4649

theorem fxok_BN_4650 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4650 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4648 fxok_BN_4649

@[expose] def ft_BN_4651 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4645 ft_BN_4650

theorem fok_BN_4651 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4651 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4645 fok_BN_4650

theorem fxok_BN_4651 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4651 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4645 fxok_BN_4650

@[expose] def ft_BN_4652 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) .leafOk)

theorem fok_BN_4652 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4652 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4652 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4652 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4653 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_4653 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4653 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4653 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4653 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4654 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4652 ft_BN_4653

theorem fok_BN_4654 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4654 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4652 fok_BN_4653

theorem fxok_BN_4654 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4654 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4652 fxok_BN_4653

@[expose] def ft_BN_4655 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))))

theorem fok_BN_4655 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4655 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4655 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4655 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4656 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4654 ft_BN_4655

theorem fok_BN_4656 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4656 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4654 fok_BN_4655

theorem fxok_BN_4656 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4656 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4654 fxok_BN_4655

@[expose] def ft_BN_4657 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ .leafOk (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk)) .leafOk))

theorem fok_BN_4657 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4657 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4657 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4657 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4658 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4658 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4658 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4658 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4658 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4659 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4659 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4659 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4659 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4659 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4660 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4658 ft_BN_4659

theorem fok_BN_4660 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4660 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4658 fok_BN_4659

theorem fxok_BN_4660 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4660 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4658 fxok_BN_4659

@[expose] def ft_BN_4661 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4657 ft_BN_4660

theorem fok_BN_4661 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4661 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4657 fok_BN_4660

theorem fxok_BN_4661 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4661 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4657 fxok_BN_4660

@[expose] def ft_BN_4662 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4656 ft_BN_4661

theorem fok_BN_4662 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4662 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4656 fok_BN_4661

theorem fxok_BN_4662 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4662 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4656 fxok_BN_4661

@[expose] def ft_BN_4663 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4651 ft_BN_4662

theorem fok_BN_4663 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4663 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4651 fok_BN_4662

theorem fxok_BN_4663 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4663 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4651 fxok_BN_4662

@[expose] def ft_BN_4664 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_4664 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4664 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4664 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4664 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4665 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty)))))

theorem fok_BN_4665 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4665 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4665 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4665 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4666 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4666 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4666 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4666 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4666 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4667 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4667 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4667 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4667 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4667 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4668 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk)))

theorem fok_BN_4668 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4668 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4668 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4668 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4669 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4667 ft_BN_4668

theorem fok_BN_4669 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4669 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4667 fok_BN_4668

theorem fxok_BN_4669 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4669 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4667 fxok_BN_4668

@[expose] def ft_BN_4670 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4666 ft_BN_4669

theorem fok_BN_4670 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4670 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4666 fok_BN_4669

theorem fxok_BN_4670 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4670 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4666 fxok_BN_4669

@[expose] def ft_BN_4671 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4665 ft_BN_4670

theorem fok_BN_4671 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4671 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4665 fok_BN_4670

theorem fxok_BN_4671 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4671 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4665 fxok_BN_4670

@[expose] def ft_BN_4672 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4664 ft_BN_4671

theorem fok_BN_4672 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4672 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4664 fok_BN_4671

theorem fxok_BN_4672 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4672 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4664 fxok_BN_4671

@[expose] def ft_BN_4673 : FiniteInitTree4 := .split 2 ⟨false, 713, 1280⟩ ft_BN_4663 ft_BN_4672

theorem fok_BN_4673 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4673 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4663 fok_BN_4672

theorem fxok_BN_4673 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4673 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4663 fxok_BN_4672

@[expose] def ft_BN_4674 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4644 ft_BN_4673

theorem fok_BN_4674 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4674 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4644 fok_BN_4673

theorem fxok_BN_4674 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4674 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4644 fxok_BN_4673

@[expose] def ft_BN_4675 : FiniteInitTree4 :=
  (.split 2 ⟨false, 713, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1403, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_4675 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4675 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4675 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4675 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4676 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ .leafOk (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk)) .leafOk))

theorem fok_BN_4676 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4676 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4676 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4676 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4677 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4677 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4677 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4677 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4677 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4678 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4678 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4678 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4678 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4678 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4679 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4677 ft_BN_4678

theorem fok_BN_4679 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4679 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4677 fok_BN_4678

theorem fxok_BN_4679 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4679 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4677 fxok_BN_4678

@[expose] def ft_BN_4680 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4676 ft_BN_4679

theorem fok_BN_4680 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4680 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4676 fok_BN_4679

theorem fxok_BN_4680 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4680 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4676 fxok_BN_4679

@[expose] def ft_BN_4681 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4681 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4681 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4681 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4681 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4682 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4682 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4682 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4682 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4682 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4683 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk))) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_4683 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4683 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4683 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4683 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4684 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4682 ft_BN_4683

theorem fok_BN_4684 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4684 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4682 fok_BN_4683

theorem fxok_BN_4684 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4684 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4682 fxok_BN_4683

@[expose] def ft_BN_4685 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4681 ft_BN_4684

theorem fok_BN_4685 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4685 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4681 fok_BN_4684

theorem fxok_BN_4685 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4685 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4681 fxok_BN_4684

@[expose] def ft_BN_4686 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4680 ft_BN_4685

theorem fok_BN_4686 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4686 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4680 fok_BN_4685

theorem fxok_BN_4686 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4686 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4680 fxok_BN_4685

@[expose] def ft_BN_4687 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4687 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4687 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4687 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4687 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4688 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4688 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4688 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4688 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4688 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4689 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4689 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4689 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4689 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4689 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4690 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4688 ft_BN_4689

theorem fok_BN_4690 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4690 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4688 fok_BN_4689

theorem fxok_BN_4690 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4690 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4688 fxok_BN_4689

@[expose] def ft_BN_4691 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4687 ft_BN_4690

theorem fok_BN_4691 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4691 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4687 fok_BN_4690

theorem fxok_BN_4691 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4691 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4687 fxok_BN_4690

@[expose] def ft_BN_4692 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 607391, 1280000⟩ .leafOk (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_4692 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4692 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4692 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4692 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4693 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ (.split 0 ⟨false, 727, 640⟩ .leafEmpty .leafOk) .leafOk))))

theorem fok_BN_4693 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4693 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4693 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4693 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4694 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk))) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4694 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4694 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4694 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4694 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4695 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4693 ft_BN_4694

theorem fok_BN_4695 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4695 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4693 fok_BN_4694

theorem fxok_BN_4695 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4695 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4693 fxok_BN_4694

@[expose] def ft_BN_4696 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4692 ft_BN_4695

theorem fok_BN_4696 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4696 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4692 fok_BN_4695

theorem fxok_BN_4696 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4696 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4692 fxok_BN_4695

@[expose] def ft_BN_4697 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4691 ft_BN_4696

theorem fok_BN_4697 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4697 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4691 fok_BN_4696

theorem fxok_BN_4697 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4697 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4691 fxok_BN_4696

@[expose] def ft_BN_4698 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4686 ft_BN_4697

theorem fok_BN_4698 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4698 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4686 fok_BN_4697

theorem fxok_BN_4698 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4698 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4686 fxok_BN_4697

@[expose] def ft_BN_4699 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty)) .leafOk) (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty))))))

theorem fok_BN_4699 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4699 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4699 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4699 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4700 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) .leafOk) .leafOk) (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty)) .leafOk))))

theorem fok_BN_4700 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4700 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4700 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4700 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4701 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4699 ft_BN_4700

theorem fok_BN_4701 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4701 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4699 fok_BN_4700

theorem fxok_BN_4701 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4701 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4699 fxok_BN_4700

@[expose] def ft_BN_4702 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4702 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4702 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4702 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4702 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4703 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty) (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4703 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4703 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4703 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4703 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4704 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4702 ft_BN_4703

theorem fok_BN_4704 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4704 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4702 fok_BN_4703

theorem fxok_BN_4704 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4704 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4702 fxok_BN_4703

@[expose] def ft_BN_4705 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4701 ft_BN_4704

theorem fok_BN_4705 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4705 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4701 fok_BN_4704

theorem fxok_BN_4705 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4705 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4701 fxok_BN_4704

@[expose] def ft_BN_4706 : FiniteInitTree4 := .split 2 ⟨false, 713, 1280⟩ ft_BN_4698 ft_BN_4705

theorem fok_BN_4706 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4706 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4698 fok_BN_4705

theorem fxok_BN_4706 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4706 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4698 fxok_BN_4705

@[expose] def ft_BN_4707 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4675 ft_BN_4706

theorem fok_BN_4707 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4707 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4675 fok_BN_4706

theorem fxok_BN_4707 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4707 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4675 fxok_BN_4706

@[expose] def ft_BN_4708 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_4674 ft_BN_4707

theorem fok_BN_4708 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4708 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4674 fok_BN_4707

theorem fxok_BN_4708 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4708 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4674 fxok_BN_4707

end BerryEsseen.Data.Finite12To14.Floor12

end

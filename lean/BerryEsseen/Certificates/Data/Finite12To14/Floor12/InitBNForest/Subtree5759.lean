module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 5759. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5715 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))

theorem fok_BN_5715 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5715 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5715 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5715 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5716 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_5716 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5716 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5716 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5716 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5717 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_5715 ft_BN_5716

theorem fok_BN_5717 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5717 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5715 fok_BN_5716

theorem fxok_BN_5717 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5717 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5715 fxok_BN_5716

@[expose] def ft_BN_5718 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5718 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5718 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5718 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5718 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5719 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5717 ft_BN_5718

theorem fok_BN_5719 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5719 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5717 fok_BN_5718

theorem fxok_BN_5719 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5719 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5717 fxok_BN_5718

@[expose] def ft_BN_5720 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5720 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5720 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5720 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5720 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5721 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_5719 ft_BN_5720

theorem fok_BN_5721 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5721 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5719 fok_BN_5720

theorem fxok_BN_5721 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5721 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5719 fxok_BN_5720

@[expose] def ft_BN_5722 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

theorem fok_BN_5722 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5722 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5722 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5722 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5723 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_5723 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5723 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5723 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5723 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5724 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_5722 ft_BN_5723

theorem fok_BN_5724 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5724 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5722 fok_BN_5723

theorem fxok_BN_5724 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5724 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5722 fxok_BN_5723

@[expose] def ft_BN_5725 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5725 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5725 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5725 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5725 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5726 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5724 ft_BN_5725

theorem fok_BN_5726 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5726 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5724 fok_BN_5725

theorem fxok_BN_5726 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5726 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5724 fxok_BN_5725

@[expose] def ft_BN_5727 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5727 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5727 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5727 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5727 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5728 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_5726 ft_BN_5727

theorem fok_BN_5728 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5728 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5726 fok_BN_5727

theorem fxok_BN_5728 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5728 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5726 fxok_BN_5727

@[expose] def ft_BN_5729 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_5721 ft_BN_5728

theorem fok_BN_5729 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5729 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5721 fok_BN_5728

theorem fxok_BN_5729 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5729 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5721 fxok_BN_5728

@[expose] def ft_BN_5730 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ .leafOk (.split 0 ⟨false, 721, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafOk)))) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty))

theorem fok_BN_5730 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5730 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5730 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5730 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5731 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5731 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5731 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5731 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5731 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5732 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_5732 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5732 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5732 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5732 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5733 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5731 ft_BN_5732

theorem fok_BN_5733 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5733 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5731 fok_BN_5732

theorem fxok_BN_5733 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_5733 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5731 fxok_BN_5732

@[expose] def ft_BN_5734 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5734 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5734 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5734 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5734 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5735 : FiniteInitTree4 := .split 3 ⟨false, 15380429, 32000000⟩ ft_BN_5733 ft_BN_5734

theorem fok_BN_5735 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5735 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5733 fok_BN_5734

theorem fxok_BN_5735 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5735 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5733 fxok_BN_5734

@[expose] def ft_BN_5736 : FiniteInitTree4 := .split 0 ⟨false, 361, 320⟩ ft_BN_5730 ft_BN_5735

theorem fok_BN_5736 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5736 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5730 fok_BN_5735

theorem fxok_BN_5736 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5736 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5730 fxok_BN_5735

@[expose] def ft_BN_5737 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 721, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk)) .leafOk)) (.split 0 ⟨false, 721, 640⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_5737 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5737 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5737 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5737 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5738 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk)) .leafOk) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 723, 640⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_5738 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5738 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5738 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5738 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5739 : FiniteInitTree4 := .split 0 ⟨false, 361, 320⟩ ft_BN_5737 ft_BN_5738

theorem fok_BN_5739 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5739 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5737 fok_BN_5738

theorem fxok_BN_5739 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5739 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5737 fxok_BN_5738

@[expose] def ft_BN_5740 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5736 ft_BN_5739

theorem fok_BN_5740 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5740 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5736 fok_BN_5739

theorem fxok_BN_5740 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5740 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5736 fxok_BN_5739

@[expose] def ft_BN_5741 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5741 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5741 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5741 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5741 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5742 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 721, 640⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty) .leafEmpty))

theorem fok_BN_5742 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5742 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5742 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5742 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5743 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5741 ft_BN_5742

theorem fok_BN_5743 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5743 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5741 fok_BN_5742

theorem fxok_BN_5743 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5743 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5741 fxok_BN_5742

@[expose] def ft_BN_5744 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5740 ft_BN_5743

theorem fok_BN_5744 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5744 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5740 fok_BN_5743

theorem fxok_BN_5744 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5744 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5740 fxok_BN_5743

@[expose] def ft_BN_5745 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5745 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5745 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5745 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5745 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5746 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_5744 ft_BN_5745

theorem fok_BN_5746 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5746 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5744 fok_BN_5745

theorem fxok_BN_5746 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5746 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5744 fxok_BN_5745

@[expose] def ft_BN_5747 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ .leafEmpty (.split 0 ⟨false, 145, 128⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafOk) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_5747 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5747 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5747 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5747 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5748 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 145, 128⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 145, 128⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_5748 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5748 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5748 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5748 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5749 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 727, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ .leafOk .leafEmpty)) .leafOk)) .leafOk)

theorem fok_BN_5749 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5749 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5749 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5749 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5750 : FiniteInitTree4 := .split 0 ⟨false, 363, 320⟩ ft_BN_5748 ft_BN_5749

theorem fok_BN_5750 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5750 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5748 fok_BN_5749

theorem fxok_BN_5750 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5750 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5748 fxok_BN_5749

@[expose] def ft_BN_5751 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5747 ft_BN_5750

theorem fok_BN_5751 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5751 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5747 fok_BN_5750

theorem fxok_BN_5751 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5751 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5747 fxok_BN_5750

@[expose] def ft_BN_5752 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1449, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))

theorem fok_BN_5752 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5752 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5752 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5752 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5753 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5751 ft_BN_5752

theorem fok_BN_5753 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5753 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5751 fok_BN_5752

theorem fxok_BN_5753 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_5753 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5751 fxok_BN_5752

@[expose] def ft_BN_5754 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5754 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5754 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5754 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5754 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5755 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_5753 ft_BN_5754

theorem fok_BN_5755 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5755 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5753 fok_BN_5754

theorem fxok_BN_5755 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5755 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5753 fxok_BN_5754

@[expose] def ft_BN_5756 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_5746 ft_BN_5755

theorem fok_BN_5756 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5756 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5746 fok_BN_5755

theorem fxok_BN_5756 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5756 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5746 fxok_BN_5755

@[expose] def ft_BN_5757 : FiniteInitTree4 := .split 2 ⟨false, 713, 1280⟩ ft_BN_5729 ft_BN_5756

theorem fok_BN_5757 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5757 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5729 fok_BN_5756

theorem fxok_BN_5757 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5757 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5729 fxok_BN_5756

@[expose] def ft_BN_5758 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5758 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5758 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5758 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5758 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5759 : FiniteInitTree4 := .split 1 ⟨false, 921663, 3200000⟩ ft_BN_5757 ft_BN_5758

theorem fok_BN_5759 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5759 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5757 fok_BN_5758

theorem fxok_BN_5759 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_5759 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5757 fxok_BN_5758

end BerryEsseen.Data.Finite12To14.Floor12

end

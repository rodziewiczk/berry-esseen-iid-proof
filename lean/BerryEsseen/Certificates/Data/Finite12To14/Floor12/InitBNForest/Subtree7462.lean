module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7462. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7420 : FiniteInitTree4 :=
  (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ .leafOk .leafOk)) .leafOk)) .leafOk)

theorem fok_BN_7420 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7420 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7420 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7420 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7421 : FiniteInitTree4 :=
  (.split 0 ⟨false, 721, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_7421 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7421 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7421 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7421 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7422 : FiniteInitTree4 :=
  (.split 0 ⟨false, 721, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7422 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7422 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7422 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7422 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7423 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_7421 ft_BN_7422

theorem fok_BN_7423 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7423 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7421 fok_BN_7422

theorem fxok_BN_7423 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7423 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7421 fxok_BN_7422

@[expose] def ft_BN_7424 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7424 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7424 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7424 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7424 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7425 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7423 ft_BN_7424

theorem fok_BN_7425 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7425 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7423 fok_BN_7424

theorem fxok_BN_7425 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7425 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7423 fxok_BN_7424

@[expose] def ft_BN_7426 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7426 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7426 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7426 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7426 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7427 : FiniteInitTree4 := .split 3 ⟨false, 15380429, 32000000⟩ ft_BN_7425 ft_BN_7426

theorem fok_BN_7427 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7427 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7425 fok_BN_7426

theorem fxok_BN_7427 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7427 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7425 fxok_BN_7426

@[expose] def ft_BN_7428 : FiniteInitTree4 :=
  (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_7428 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7428 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7428 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7428 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7429 : FiniteInitTree4 :=
  (.split 0 ⟨false, 723, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_7429 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7429 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7429 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7429 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7430 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_7428 ft_BN_7429

theorem fok_BN_7430 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7430 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7428 fok_BN_7429

theorem fxok_BN_7430 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7430 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7428 fxok_BN_7429

@[expose] def ft_BN_7431 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7431 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7431 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7431 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7431 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7432 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7430 ft_BN_7431

theorem fok_BN_7432 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7432 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7430 fok_BN_7431

theorem fxok_BN_7432 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ } ft_BN_7432 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7430 fxok_BN_7431

@[expose] def ft_BN_7433 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7433 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7433 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7433 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7433 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7434 : FiniteInitTree4 := .split 3 ⟨false, 15380429, 32000000⟩ ft_BN_7432 ft_BN_7433

theorem fok_BN_7434 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7434 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7432 fok_BN_7433

theorem fxok_BN_7434 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7434 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨15380429, 32000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15380429, 32000000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7432 fxok_BN_7433

@[expose] def ft_BN_7435 : FiniteInitTree4 := .split 0 ⟨false, 361, 320⟩ ft_BN_7427 ft_BN_7434

theorem fok_BN_7435 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7435 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7427 fok_BN_7434

theorem fxok_BN_7435 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7435 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨361, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨361, 320⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7427 fxok_BN_7434

@[expose] def ft_BN_7436 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 721, 640⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 723, 640⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

theorem fok_BN_7436 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7436 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7436 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7436 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7437 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7435 ft_BN_7436

theorem fok_BN_7437 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7437 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7435 fok_BN_7436

theorem fxok_BN_7437 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7437 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7435 fxok_BN_7436

@[expose] def ft_BN_7438 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7420 ft_BN_7437

theorem fok_BN_7438 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7438 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7420 fok_BN_7437

theorem fxok_BN_7438 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7438 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7420 fxok_BN_7437

@[expose] def ft_BN_7439 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7439 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7439 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7439 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7439 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7440 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_7438 ft_BN_7439

theorem fok_BN_7440 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7440 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7438 fok_BN_7439

theorem fxok_BN_7440 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7440 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7438 fxok_BN_7439

@[expose] def ft_BN_7441 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_7441 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7441 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7441 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7441 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7442 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 145, 128⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 145, 128⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)

theorem fok_BN_7442 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7442 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7442 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7442 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7443 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 727, 640⟩ (.split 3 ⟨false, 30728249, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30728249, 64000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty)

theorem fok_BN_7443 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7443 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7443 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7443 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7444 : FiniteInitTree4 := .split 0 ⟨false, 363, 320⟩ ft_BN_7442 ft_BN_7443

theorem fok_BN_7444 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7444 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7442 fok_BN_7443

theorem fxok_BN_7444 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7444 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7442 fxok_BN_7443

@[expose] def ft_BN_7445 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 145, 128⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

theorem fok_BN_7445 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7445 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7445 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7445 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7446 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7444 ft_BN_7445

theorem fok_BN_7446 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7446 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7444 fok_BN_7445

theorem fxok_BN_7446 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7446 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7444 fxok_BN_7445

@[expose] def ft_BN_7447 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7441 ft_BN_7446

theorem fok_BN_7447 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7447 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7441 fok_BN_7446

theorem fxok_BN_7447 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7447 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7441 fxok_BN_7446

@[expose] def ft_BN_7448 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7448 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7448 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7448 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7448 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7449 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_7447 ft_BN_7448

theorem fok_BN_7449 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7449 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7447 fok_BN_7448

theorem fxok_BN_7449 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7449 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7447 fxok_BN_7448

@[expose] def ft_BN_7450 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_7440 ft_BN_7449

theorem fok_BN_7450 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7450 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7440 fok_BN_7449

theorem fxok_BN_7450 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7450 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7440 fxok_BN_7449

@[expose] def ft_BN_7451 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8909409, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafEmpty) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

theorem fok_BN_7451 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7451 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7451 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7451 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7452 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7452 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7452 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7452 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7452 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7453 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_7451 ft_BN_7452

theorem fok_BN_7453 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7453 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7451 fok_BN_7452

theorem fxok_BN_7453 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7453 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7451 fxok_BN_7452

@[expose] def ft_BN_7454 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_7454 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7454 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7454 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7454 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7455 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_7455 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7455 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7455 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7455 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7456 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7454 ft_BN_7455

theorem fok_BN_7456 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7456 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7454 fok_BN_7455

theorem fxok_BN_7456 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7456 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7454 fxok_BN_7455

@[expose] def ft_BN_7457 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7457 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7457 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7457 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7457 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7458 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_7456 ft_BN_7457

theorem fok_BN_7458 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7458 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7456 fok_BN_7457

theorem fxok_BN_7458 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7458 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7456 fxok_BN_7457

@[expose] def ft_BN_7459 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_7453 ft_BN_7458

theorem fok_BN_7459 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7459 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7453 fok_BN_7458

theorem fxok_BN_7459 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7459 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7453 fxok_BN_7458

@[expose] def ft_BN_7460 : FiniteInitTree4 := .split 2 ⟨false, 759, 1280⟩ ft_BN_7450 ft_BN_7459

theorem fok_BN_7460 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7460 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7450 fok_BN_7459

theorem fxok_BN_7460 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7460 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7450 fxok_BN_7459

@[expose] def ft_BN_7461 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7461 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7461 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7461 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7461 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7462 : FiniteInitTree4 := .split 1 ⟨false, 921663, 3200000⟩ ft_BN_7460 ft_BN_7461

theorem fok_BN_7462 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7462 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7460 fok_BN_7461

theorem fxok_BN_7462 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7462 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7460 fxok_BN_7461

end BerryEsseen.Data.Finite12To14.Floor12

end

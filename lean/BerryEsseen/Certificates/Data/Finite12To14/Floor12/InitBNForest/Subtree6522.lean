module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 6522. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_6458 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_6458 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6458 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6458 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6458 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6459 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_6459 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6459 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6459 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6459 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6460 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_6458 ft_BN_6459

theorem fok_BN_6460 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6460 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6458 fok_BN_6459

theorem fxok_BN_6460 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6460 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6458 fxok_BN_6459

@[expose] def ft_BN_6461 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6461 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6461 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6461 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6461 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6462 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_6460 ft_BN_6461

theorem fok_BN_6462 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6462 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6460 fok_BN_6461

theorem fxok_BN_6462 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6462 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6460 fxok_BN_6461

@[expose] def ft_BN_6463 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_6463 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6463 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6463 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6463 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6464 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6462 ft_BN_6463

theorem fok_BN_6464 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6464 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6462 fok_BN_6463

theorem fxok_BN_6464 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6464 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6462 fxok_BN_6463

@[expose] def ft_BN_6465 : FiniteInitTree4 :=
  (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk))

theorem fok_BN_6465 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6465 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6465 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6465 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6466 : FiniteInitTree4 :=
  (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk) (.split 2 ⟨false, 5911, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafEmpty) .leafOk) .leafOk))) (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_6466 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6466 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6466 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6466 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6467 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6465 ft_BN_6466

theorem fok_BN_6467 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6467 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6465 fok_BN_6466

theorem fxok_BN_6467 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6467 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6465 fxok_BN_6466

@[expose] def ft_BN_6468 : FiniteInitTree4 :=
  (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 5957, 10240⟩ (.split 0 ⟨false, 1469, 1280⟩ .leafOk (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 1469, 1280⟩ .leafOk .leafOk))) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk))

theorem fok_BN_6468 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6468 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6468 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6468 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6469 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_6469 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 34715973, 128000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6469 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6469 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 34715973, 128000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6469 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6470 : FiniteInitTree4 :=
  (.split 2 ⟨false, 5957, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_6470 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 34715973, 128000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6470 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6470 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 34715973, 128000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6470 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6471 : FiniteInitTree4 := .split 1 ⟨false, 34715973, 128000000⟩ ft_BN_6469 ft_BN_6470

theorem fok_BN_6471 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6471 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 34715973, 128000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 34715973, 128000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6469 fok_BN_6470

theorem fxok_BN_6471 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ } ft_BN_6471 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 34715973, 128000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 34715973, 128000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6469 fxok_BN_6470

@[expose] def ft_BN_6472 : FiniteInitTree4 :=
  (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk)

theorem fok_BN_6472 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨29945633, 64000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6472 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6472 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨29945633, 64000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6472 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6473 : FiniteInitTree4 := .split 3 ⟨false, 29945633, 64000000⟩ ft_BN_6471 ft_BN_6472

theorem fok_BN_6473 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6473 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨29945633, 64000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6471 fok_BN_6472

theorem fxok_BN_6473 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6473 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨29945633, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨29945633, 64000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6471 fxok_BN_6472

@[expose] def ft_BN_6474 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6468 ft_BN_6473

theorem fok_BN_6474 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6474 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6468 fok_BN_6473

theorem fxok_BN_6474 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6474 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6468 fxok_BN_6473

@[expose] def ft_BN_6475 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_6467 ft_BN_6474

theorem fok_BN_6475 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6475 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6467 fok_BN_6474

theorem fxok_BN_6475 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6475 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6467 fxok_BN_6474

@[expose] def ft_BN_6476 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty))))

theorem fok_BN_6476 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6476 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6476 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6476 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6477 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_6475 ft_BN_6476

theorem fok_BN_6477 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6477 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6475 fok_BN_6476

theorem fxok_BN_6477 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6477 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6475 fxok_BN_6476

@[expose] def ft_BN_6478 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafOk .leafOk)

theorem fok_BN_6478 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6478 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6478 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6478 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6479 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30010851, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5911, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_6479 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6479 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6479 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6479 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6480 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_6480 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6480 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6480 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6480 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6481 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_6479 ft_BN_6480

theorem fok_BN_6481 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6481 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6479 fok_BN_6480

theorem fxok_BN_6481 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6481 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6479 fxok_BN_6480

@[expose] def ft_BN_6482 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_6478 ft_BN_6481

theorem fok_BN_6482 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6482 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6478 fok_BN_6481

theorem fxok_BN_6482 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6482 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6478 fxok_BN_6481

@[expose] def ft_BN_6483 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6477 ft_BN_6482

theorem fok_BN_6483 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6483 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6477 fok_BN_6482

theorem fxok_BN_6483 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6483 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6477 fxok_BN_6482

@[expose] def ft_BN_6484 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6464 ft_BN_6483

theorem fok_BN_6484 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6484 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6464 fok_BN_6483

theorem fxok_BN_6484 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6484 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6464 fxok_BN_6483

@[expose] def ft_BN_6485 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk))))

theorem fok_BN_6485 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6485 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6485 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6485 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6486 : FiniteInitTree4 :=
  (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6003, 10240⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafOk))

theorem fok_BN_6486 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6486 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6486 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6486 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6487 : FiniteInitTree4 :=
  (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6003, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 59858657, 128000000⟩ (.split 1 ⟨false, 69739167, 256000000⟩ .leafOk .leafOk) .leafOk)) .leafEmpty)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafOk))

theorem fok_BN_6487 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6487 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6487 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6487 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6488 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6486 ft_BN_6487

theorem fok_BN_6488 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6488 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6486 fok_BN_6487

theorem fxok_BN_6488 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6488 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6486 fxok_BN_6487

@[expose] def ft_BN_6489 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6489 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6489 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6489 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6489 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6490 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_6488 ft_BN_6489

theorem fok_BN_6490 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6490 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6488 fok_BN_6489

theorem fxok_BN_6490 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6490 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6488 fxok_BN_6489

@[expose] def ft_BN_6491 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_6491 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6491 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6491 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6491 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6492 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_6492 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6492 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6492 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6492 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6493 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_6491 ft_BN_6492

theorem fok_BN_6493 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6493 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6491 fok_BN_6492

theorem fxok_BN_6493 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6493 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6491 fxok_BN_6492

@[expose] def ft_BN_6494 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_6490 ft_BN_6493

theorem fok_BN_6494 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6494 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6490 fok_BN_6493

theorem fxok_BN_6494 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6494 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6490 fxok_BN_6493

@[expose] def ft_BN_6495 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafEmpty)

theorem fok_BN_6495 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6495 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6495 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6495 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6496 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafOk .leafOk)))

theorem fok_BN_6496 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6496 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6496 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6496 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6497 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)))

theorem fok_BN_6497 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6497 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6497 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6497 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6498 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 70968051, 256000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 70968051, 256000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)))

theorem fok_BN_6498 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6498 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6498 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6498 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6499 : FiniteInitTree4 := .split 3 ⟨false, 30010851, 64000000⟩ ft_BN_6497 ft_BN_6498

theorem fok_BN_6499 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6499 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6497 fok_BN_6498

theorem fxok_BN_6499 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6499 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6497 fxok_BN_6498

@[expose] def ft_BN_6500 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6496 ft_BN_6499

theorem fok_BN_6500 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6500 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6496 fok_BN_6499

theorem fxok_BN_6500 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6500 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6496 fxok_BN_6499

@[expose] def ft_BN_6501 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_6501 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6501 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6501 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6501 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6502 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_6500 ft_BN_6501

theorem fok_BN_6502 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6502 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6500 fok_BN_6501

theorem fxok_BN_6502 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6502 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6500 fxok_BN_6501

@[expose] def ft_BN_6503 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_6495 ft_BN_6502

theorem fok_BN_6503 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6503 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6495 fok_BN_6502

theorem fxok_BN_6503 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6503 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6495 fxok_BN_6502

@[expose] def ft_BN_6504 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6494 ft_BN_6503

theorem fok_BN_6504 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6504 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6494 fok_BN_6503

theorem fxok_BN_6504 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6504 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6494 fxok_BN_6503

@[expose] def ft_BN_6505 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6485 ft_BN_6504

theorem fok_BN_6505 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6505 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6485 fok_BN_6504

theorem fxok_BN_6505 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6505 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6485 fxok_BN_6504

@[expose] def ft_BN_6506 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_6484 ft_BN_6505

theorem fok_BN_6506 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6506 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6484 fok_BN_6505

theorem fxok_BN_6506 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6506 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6484 fxok_BN_6505

@[expose] def ft_BN_6507 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6507 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6507 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6507 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6507 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6508 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6508 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6508 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6508 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6508 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6509 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6509 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6509 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6509 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6509 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6510 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6510 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6510 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6510 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6510 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6511 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_6511 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6511 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6511 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6511 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6512 : FiniteInitTree4 :=
  (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6049, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 59989093, 128000000⟩ .leafEmpty (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_6512 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6512 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6512 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6512 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6513 : FiniteInitTree4 :=
  (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6049, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

theorem fok_BN_6513 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6513 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6513 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6513 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6514 : FiniteInitTree4 := .split 3 ⟨false, 30010851, 64000000⟩ ft_BN_6512 ft_BN_6513

theorem fok_BN_6514 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6514 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6512 fok_BN_6513

theorem fxok_BN_6514 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6514 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6512 fxok_BN_6513

@[expose] def ft_BN_6515 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6511 ft_BN_6514

theorem fok_BN_6515 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6515 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6511 fok_BN_6514

theorem fxok_BN_6515 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6515 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6511 fxok_BN_6514

@[expose] def ft_BN_6516 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_6510 ft_BN_6515

theorem fok_BN_6516 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6516 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6510 fok_BN_6515

theorem fxok_BN_6516 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6516 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6510 fxok_BN_6515

@[expose] def ft_BN_6517 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6517 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6517 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6517 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6517 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6518 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_6516 ft_BN_6517

theorem fok_BN_6518 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6518 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6516 fok_BN_6517

theorem fxok_BN_6518 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6518 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6516 fxok_BN_6517

@[expose] def ft_BN_6519 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6509 ft_BN_6518

theorem fok_BN_6519 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6519 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6509 fok_BN_6518

theorem fxok_BN_6519 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6519 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6509 fxok_BN_6518

@[expose] def ft_BN_6520 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6508 ft_BN_6519

theorem fok_BN_6520 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6520 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6508 fok_BN_6519

theorem fxok_BN_6520 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6520 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6508 fxok_BN_6519

@[expose] def ft_BN_6521 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_6507 ft_BN_6520

theorem fok_BN_6521 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6521 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6507 fok_BN_6520

theorem fxok_BN_6521 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6521 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6507 fxok_BN_6520

@[expose] def ft_BN_6522 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_6506 ft_BN_6521

theorem fok_BN_6522 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6522 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6506 fok_BN_6521

theorem fxok_BN_6522 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6522 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6506 fxok_BN_6521

end BerryEsseen.Data.Finite12To14.Floor12

end

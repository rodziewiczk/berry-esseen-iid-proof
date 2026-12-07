module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1502. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1402 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_1402 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1402 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1402 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1402 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1403 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty)

theorem fok_BN_1403 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1403 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1403 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1403 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1404 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 759, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 759, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) .leafEmpty)))

theorem fok_BN_1404 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1404 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1404 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1404 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1405 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1405 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1405 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1405 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1405 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1406 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 161, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 161, 512⟩ .leafEmpty .leafOk)))

theorem fok_BN_1406 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1406 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1406 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1406 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1407 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1405 ft_BN_1406

theorem fok_BN_1407 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1407 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1405 fok_BN_1406

theorem fxok_BN_1407 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1407 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1405 fxok_BN_1406

@[expose] def ft_BN_1408 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1404 ft_BN_1407

theorem fok_BN_1408 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1408 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1404 fok_BN_1407

theorem fxok_BN_1408 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1408 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1404 fxok_BN_1407

@[expose] def ft_BN_1409 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1409 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1409 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1409 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1409 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1410 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1408 ft_BN_1409

theorem fok_BN_1410 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1410 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1408 fok_BN_1409

theorem fxok_BN_1410 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1410 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1408 fxok_BN_1409

@[expose] def ft_BN_1411 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1403 ft_BN_1410

theorem fok_BN_1411 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1411 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1403 fok_BN_1410

theorem fxok_BN_1411 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1411 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1403 fxok_BN_1410

@[expose] def ft_BN_1412 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1402 ft_BN_1411

theorem fok_BN_1412 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1412 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1402 fok_BN_1411

theorem fxok_BN_1412 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1412 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1402 fxok_BN_1411

@[expose] def ft_BN_1413 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_1413 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1413 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1413 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1413 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1414 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 897, 2560⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1414 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1414 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1414 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1414 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1415 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1413 ft_BN_1414

theorem fok_BN_1415 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1415 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1413 fok_BN_1414

theorem fxok_BN_1415 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1415 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1413 fxok_BN_1414

@[expose] def ft_BN_1416 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1416 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1416 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1416 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1416 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1417 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1415 ft_BN_1416

theorem fok_BN_1417 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1417 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1415 fok_BN_1416

theorem fxok_BN_1417 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1417 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1415 fxok_BN_1416

@[expose] def ft_BN_1418 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1418 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1418 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1418 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1418 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1419 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1419 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1419 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1419 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1419 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1420 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1418 ft_BN_1419

theorem fok_BN_1420 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1420 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1418 fok_BN_1419

theorem fxok_BN_1420 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1420 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1418 fxok_BN_1419

@[expose] def ft_BN_1421 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1421 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1421 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1421 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1421 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1422 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1420 ft_BN_1421

theorem fok_BN_1422 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1422 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1420 fok_BN_1421

theorem fxok_BN_1422 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1422 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1420 fxok_BN_1421

@[expose] def ft_BN_1423 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1417 ft_BN_1422

theorem fok_BN_1423 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1423 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1417 fok_BN_1422

theorem fxok_BN_1423 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1423 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1417 fxok_BN_1422

@[expose] def ft_BN_1424 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty))

theorem fok_BN_1424 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1424 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1424 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1424 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1425 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk))) .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 851, 2560⟩ .leafEmpty .leafOk)))

theorem fok_BN_1425 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1425 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1425 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1425 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1426 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1424 ft_BN_1425

theorem fok_BN_1426 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1426 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1424 fok_BN_1425

theorem fxok_BN_1426 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1426 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1424 fxok_BN_1425

@[expose] def ft_BN_1427 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1427 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1427 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1427 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1427 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1428 : FiniteInitTree4 :=
  (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1428 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1428 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1428 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1428 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1429 : FiniteInitTree4 :=
  (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_1429 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1429 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1429 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1429 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1430 : FiniteInitTree4 := .split 1 ⟨false, 5222757, 32000000⟩ ft_BN_1428 ft_BN_1429

theorem fok_BN_1430 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1430 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1428 fok_BN_1429

theorem fxok_BN_1430 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1430 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1428 fxok_BN_1429

@[expose] def ft_BN_1431 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1431 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1431 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1431 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1431 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1432 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1430 ft_BN_1431

theorem fok_BN_1432 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1432 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1430 fok_BN_1431

theorem fxok_BN_1432 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1432 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1430 fxok_BN_1431

@[expose] def ft_BN_1433 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1427 ft_BN_1432

theorem fok_BN_1433 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1433 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1427 fok_BN_1432

theorem fxok_BN_1433 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1433 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1427 fxok_BN_1432

@[expose] def ft_BN_1434 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1426 ft_BN_1433

theorem fok_BN_1434 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1434 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1426 fok_BN_1433

theorem fxok_BN_1434 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1434 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1426 fxok_BN_1433

@[expose] def ft_BN_1435 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1435 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1435 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1435 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1435 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1436 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1434 ft_BN_1435

theorem fok_BN_1436 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1436 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1434 fok_BN_1435

theorem fxok_BN_1436 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1436 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1434 fxok_BN_1435

@[expose] def ft_BN_1437 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1437 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1437 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1437 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1437 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1438 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1438 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1438 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1438 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1438 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1439 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 851, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)))

theorem fok_BN_1439 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1439 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1439 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1439 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1440 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1438 ft_BN_1439

theorem fok_BN_1440 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1440 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1438 fok_BN_1439

theorem fxok_BN_1440 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1440 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1438 fxok_BN_1439

@[expose] def ft_BN_1441 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1437 ft_BN_1440

theorem fok_BN_1441 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1441 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1437 fok_BN_1440

theorem fxok_BN_1441 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1441 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1437 fxok_BN_1440

@[expose] def ft_BN_1442 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1442 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1442 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1442 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1442 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1443 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1443 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1443 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1443 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1443 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1444 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)))))

theorem fok_BN_1444 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1444 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1444 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1444 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1445 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1443 ft_BN_1444

theorem fok_BN_1445 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1445 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1443 fok_BN_1444

theorem fxok_BN_1445 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1445 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1443 fxok_BN_1444

@[expose] def ft_BN_1446 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1442 ft_BN_1445

theorem fok_BN_1446 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1446 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1442 fok_BN_1445

theorem fxok_BN_1446 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1446 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1442 fxok_BN_1445

@[expose] def ft_BN_1447 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1441 ft_BN_1446

theorem fok_BN_1447 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1447 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1441 fok_BN_1446

theorem fxok_BN_1447 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1447 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1441 fxok_BN_1446

@[expose] def ft_BN_1448 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_1448 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1448 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1448 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1448 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1449 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1447 ft_BN_1448

theorem fok_BN_1449 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1449 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1447 fok_BN_1448

theorem fxok_BN_1449 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1449 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1447 fxok_BN_1448

@[expose] def ft_BN_1450 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1436 ft_BN_1449

theorem fok_BN_1450 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1450 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1436 fok_BN_1449

theorem fxok_BN_1450 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1450 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1436 fxok_BN_1449

@[expose] def ft_BN_1451 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1423 ft_BN_1450

theorem fok_BN_1451 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1451 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1423 fok_BN_1450

theorem fxok_BN_1451 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1451 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1423 fxok_BN_1450

@[expose] def ft_BN_1452 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1412 ft_BN_1451

theorem fok_BN_1452 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1452 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1412 fok_BN_1451

theorem fxok_BN_1452 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1452 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1412 fxok_BN_1451

@[expose] def ft_BN_1453 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1453 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1453 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1453 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1453 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1454 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_1452 ft_BN_1453

theorem fok_BN_1454 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1454 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1452 fok_BN_1453

theorem fxok_BN_1454 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1454 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1452 fxok_BN_1453

@[expose] def ft_BN_1455 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1455 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1455 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1455 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1455 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1456 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_1456 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1456 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1456 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1456 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1457 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 161, 512⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1457 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1457 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1457 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1457 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1458 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1456 ft_BN_1457

theorem fok_BN_1458 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1458 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1456 fok_BN_1457

theorem fxok_BN_1458 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1458 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1456 fxok_BN_1457

@[expose] def ft_BN_1459 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1459 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1459 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1459 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1459 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1460 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1458 ft_BN_1459

theorem fok_BN_1460 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1460 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1458 fok_BN_1459

theorem fxok_BN_1460 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1460 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1458 fxok_BN_1459

@[expose] def ft_BN_1461 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1461 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1461 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1461 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1461 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1462 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1462 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1462 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1462 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1462 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1463 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1461 ft_BN_1462

theorem fok_BN_1463 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1463 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1461 fok_BN_1462

theorem fxok_BN_1463 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1463 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1461 fxok_BN_1462

@[expose] def ft_BN_1464 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafEmpty .leafOk))

theorem fok_BN_1464 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1464 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1464 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1464 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1465 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1463 ft_BN_1464

theorem fok_BN_1465 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1465 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1463 fok_BN_1464

theorem fxok_BN_1465 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1465 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1463 fxok_BN_1464

@[expose] def ft_BN_1466 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1460 ft_BN_1465

theorem fok_BN_1466 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1466 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1460 fok_BN_1465

theorem fxok_BN_1466 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1466 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1460 fxok_BN_1465

@[expose] def ft_BN_1467 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1455 ft_BN_1466

theorem fok_BN_1467 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1467 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1455 fok_BN_1466

theorem fxok_BN_1467 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1467 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1455 fxok_BN_1466

@[expose] def ft_BN_1468 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1468 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1468 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1468 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1468 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1469 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_1469 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1469 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1469 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1469 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1470 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1468 ft_BN_1469

theorem fok_BN_1470 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1470 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1468 fok_BN_1469

theorem fxok_BN_1470 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1470 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1468 fxok_BN_1469

@[expose] def ft_BN_1471 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_1471 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1471 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1471 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1471 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1472 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1470 ft_BN_1471

theorem fok_BN_1472 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1472 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1470 fok_BN_1471

theorem fxok_BN_1472 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1472 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1470 fxok_BN_1471

@[expose] def ft_BN_1473 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 437, 1280⟩ .leafOk .leafOk))

theorem fok_BN_1473 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1473 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1473 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1473 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1474 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1472 ft_BN_1473

theorem fok_BN_1474 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1474 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1472 fok_BN_1473

theorem fxok_BN_1474 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1474 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1472 fxok_BN_1473

@[expose] def ft_BN_1475 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)) .leafOk)

theorem fok_BN_1475 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1475 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1475 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1475 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1476 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk)))) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_1476 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1476 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1476 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1476 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1477 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1475 ft_BN_1476

theorem fok_BN_1477 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1477 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1475 fok_BN_1476

theorem fxok_BN_1477 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1477 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1475 fxok_BN_1476

@[expose] def ft_BN_1478 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk))) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_1478 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1478 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1478 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1478 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1479 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_1479 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1479 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1479 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1479 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1480 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)

theorem fok_BN_1480 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1480 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1480 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1480 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1481 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1479 ft_BN_1480

theorem fok_BN_1481 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1481 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1479 fok_BN_1480

theorem fxok_BN_1481 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1481 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1479 fxok_BN_1480

@[expose] def ft_BN_1482 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1478 ft_BN_1481

theorem fok_BN_1482 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1482 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1478 fok_BN_1481

theorem fxok_BN_1482 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1482 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1478 fxok_BN_1481

@[expose] def ft_BN_1483 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1477 ft_BN_1482

theorem fok_BN_1483 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1483 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1477 fok_BN_1482

theorem fxok_BN_1483 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1483 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1477 fxok_BN_1482

@[expose] def ft_BN_1484 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk))) .leafEmpty)))

theorem fok_BN_1484 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1484 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1484 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1484 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1485 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1485 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1485 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1485 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1485 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1486 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_1486 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1486 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1486 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1486 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1487 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 897, 2560⟩ .leafEmpty .leafOk))

theorem fok_BN_1487 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1487 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1487 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1487 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1488 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1486 ft_BN_1487

theorem fok_BN_1488 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1488 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1486 fok_BN_1487

theorem fxok_BN_1488 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1488 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1486 fxok_BN_1487

@[expose] def ft_BN_1489 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1485 ft_BN_1488

theorem fok_BN_1489 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1489 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1485 fok_BN_1488

theorem fxok_BN_1489 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1489 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1485 fxok_BN_1488

@[expose] def ft_BN_1490 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1484 ft_BN_1489

theorem fok_BN_1490 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1490 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1484 fok_BN_1489

theorem fxok_BN_1490 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1490 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1484 fxok_BN_1489

@[expose] def ft_BN_1491 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1483 ft_BN_1490

theorem fok_BN_1491 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1491 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1483 fok_BN_1490

theorem fxok_BN_1491 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1491 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1483 fxok_BN_1490

@[expose] def ft_BN_1492 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1492 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1492 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1492 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1492 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1493 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1493 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1493 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1493 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1493 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1494 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1492 ft_BN_1493

theorem fok_BN_1494 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1494 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1492 fok_BN_1493

theorem fxok_BN_1494 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1494 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1492 fxok_BN_1493

@[expose] def ft_BN_1495 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_1495 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1495 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1495 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1495 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1496 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1494 ft_BN_1495

theorem fok_BN_1496 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1496 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1494 fok_BN_1495

theorem fxok_BN_1496 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1496 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1494 fxok_BN_1495

@[expose] def ft_BN_1497 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1491 ft_BN_1496

theorem fok_BN_1497 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1497 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1491 fok_BN_1496

theorem fxok_BN_1497 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1497 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1491 fxok_BN_1496

@[expose] def ft_BN_1498 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1474 ft_BN_1497

theorem fok_BN_1498 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1498 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1474 fok_BN_1497

theorem fxok_BN_1498 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1498 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1474 fxok_BN_1497

@[expose] def ft_BN_1499 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1467 ft_BN_1498

theorem fok_BN_1499 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1499 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1467 fok_BN_1498

theorem fxok_BN_1499 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1499 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1467 fxok_BN_1498

@[expose] def ft_BN_1500 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1500 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1500 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1500 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1500 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1501 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_1499 ft_BN_1500

theorem fok_BN_1501 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1501 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1499 fok_BN_1500

theorem fxok_BN_1501 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1501 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1499 fxok_BN_1500

@[expose] def ft_BN_1502 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_1454 ft_BN_1501

theorem fok_BN_1502 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1502 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1454 fok_BN_1501

theorem fxok_BN_1502 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1502 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1454 fxok_BN_1501

end BerryEsseen.Data.Finite12To14.Floor12

end

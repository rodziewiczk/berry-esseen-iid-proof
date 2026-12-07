module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2464. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_2404 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty .leafOk))

theorem fok_BN_2404 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2404 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2404 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2404 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2405 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2405 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2405 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2405 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2405 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2406 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk))) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_2406 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2406 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2406 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2406 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2407 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafEmpty)) .leafOk))

theorem fok_BN_2407 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2407 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2407 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2407 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2408 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_2406 ft_BN_2407

theorem fok_BN_2408 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2408 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2406 fok_BN_2407

theorem fxok_BN_2408 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2408 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2406 fxok_BN_2407

@[expose] def ft_BN_2409 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2405 ft_BN_2408

theorem fok_BN_2409 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2409 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2405 fok_BN_2408

theorem fxok_BN_2409 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2409 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2405 fxok_BN_2408

@[expose] def ft_BN_2410 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk))

theorem fok_BN_2410 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2410 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2410 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2410 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2411 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2409 ft_BN_2410

theorem fok_BN_2411 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2411 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2409 fok_BN_2410

theorem fxok_BN_2411 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2411 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2409 fxok_BN_2410

@[expose] def ft_BN_2412 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2404 ft_BN_2411

theorem fok_BN_2412 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2412 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2404 fok_BN_2411

theorem fxok_BN_2412 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2412 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2404 fxok_BN_2411

@[expose] def ft_BN_2413 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2413 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2413 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2413 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2413 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2414 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_2412 ft_BN_2413

theorem fok_BN_2414 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2414 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2412 fok_BN_2413

theorem fxok_BN_2414 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2414 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2412 fxok_BN_2413

@[expose] def ft_BN_2415 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_2415 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2415 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2415 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2415 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2416 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2416 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2416 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2416 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2416 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2417 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2415 ft_BN_2416

theorem fok_BN_2417 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2417 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2415 fok_BN_2416

theorem fxok_BN_2417 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2417 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2415 fxok_BN_2416

@[expose] def ft_BN_2418 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_2418 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2418 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2418 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2418 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2419 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk)

theorem fok_BN_2419 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2419 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2419 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2419 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2420 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2418 ft_BN_2419

theorem fok_BN_2420 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2420 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2418 fok_BN_2419

theorem fxok_BN_2420 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2420 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2418 fxok_BN_2419

@[expose] def ft_BN_2421 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2417 ft_BN_2420

theorem fok_BN_2421 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2421 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2417 fok_BN_2420

theorem fxok_BN_2421 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2421 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2417 fxok_BN_2420

@[expose] def ft_BN_2422 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2422 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2422 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2422 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2422 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2423 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2423 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2423 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2423 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2423 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2424 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_2422 ft_BN_2423

theorem fok_BN_2424 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2424 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2422 fok_BN_2423

theorem fxok_BN_2424 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2424 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2422 fxok_BN_2423

@[expose] def ft_BN_2425 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2425 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2425 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2425 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2425 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2426 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2426 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2426 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2426 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2426 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2427 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_2425 ft_BN_2426

theorem fok_BN_2427 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2427 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2425 fok_BN_2426

theorem fxok_BN_2427 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2427 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2425 fxok_BN_2426

@[expose] def ft_BN_2428 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2424 ft_BN_2427

theorem fok_BN_2428 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2428 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2424 fok_BN_2427

theorem fxok_BN_2428 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2428 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2424 fxok_BN_2427

@[expose] def ft_BN_2429 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk) (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk))))

theorem fok_BN_2429 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2429 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2429 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2429 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2430 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk))) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2430 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2430 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2430 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2430 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2431 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_2429 ft_BN_2430

theorem fok_BN_2431 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2431 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2429 fok_BN_2430

theorem fxok_BN_2431 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2431 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2429 fxok_BN_2430

@[expose] def ft_BN_2432 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2432 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2432 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2432 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2432 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2433 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2433 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2433 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2433 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2433 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2434 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_2432 ft_BN_2433

theorem fok_BN_2434 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2434 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2432 fok_BN_2433

theorem fxok_BN_2434 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2434 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2432 fxok_BN_2433

@[expose] def ft_BN_2435 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2431 ft_BN_2434

theorem fok_BN_2435 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2435 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2431 fok_BN_2434

theorem fxok_BN_2435 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2435 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2431 fxok_BN_2434

@[expose] def ft_BN_2436 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2428 ft_BN_2435

theorem fok_BN_2436 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2436 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2428 fok_BN_2435

theorem fxok_BN_2436 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2436 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2428 fxok_BN_2435

@[expose] def ft_BN_2437 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2421 ft_BN_2436

theorem fok_BN_2437 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2437 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2421 fok_BN_2436

theorem fxok_BN_2437 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2437 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2421 fxok_BN_2436

@[expose] def ft_BN_2438 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_2438 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2438 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2438 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2438 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2439 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2439 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2439 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2439 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2439 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2440 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2438 ft_BN_2439

theorem fok_BN_2440 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2440 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2438 fok_BN_2439

theorem fxok_BN_2440 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2440 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2438 fxok_BN_2439

@[expose] def ft_BN_2441 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_2441 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2441 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2441 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2441 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2442 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_2442 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2442 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2442 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2442 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2443 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2441 ft_BN_2442

theorem fok_BN_2443 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2443 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2441 fok_BN_2442

theorem fxok_BN_2443 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2443 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2441 fxok_BN_2442

@[expose] def ft_BN_2444 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2440 ft_BN_2443

theorem fok_BN_2444 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2444 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2440 fok_BN_2443

theorem fxok_BN_2444 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2444 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2440 fxok_BN_2443

@[expose] def ft_BN_2445 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafEmpty) .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2445 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2445 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2445 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2445 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2446 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafEmpty))))

theorem fok_BN_2446 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2446 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2446 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2446 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2447 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_2445 ft_BN_2446

theorem fok_BN_2447 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2447 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2445 fok_BN_2446

theorem fxok_BN_2447 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2447 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2445 fxok_BN_2446

@[expose] def ft_BN_2448 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2448 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2448 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2448 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2448 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2449 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2449 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2449 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2449 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2449 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2450 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_2448 ft_BN_2449

theorem fok_BN_2450 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2450 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2448 fok_BN_2449

theorem fxok_BN_2450 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2450 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2448 fxok_BN_2449

@[expose] def ft_BN_2451 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2447 ft_BN_2450

theorem fok_BN_2451 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2451 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2447 fok_BN_2450

theorem fxok_BN_2451 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2451 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2447 fxok_BN_2450

@[expose] def ft_BN_2452 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_2452 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2452 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2452 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2452 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2453 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafEmpty)) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk)) .leafOk))

theorem fok_BN_2453 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2453 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2453 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2453 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2454 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_2452 ft_BN_2453

theorem fok_BN_2454 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2454 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2452 fok_BN_2453

theorem fxok_BN_2454 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2454 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2452 fxok_BN_2453

@[expose] def ft_BN_2455 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2455 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2455 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2455 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2455 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2456 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_2456 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2456 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2456 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2456 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2457 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 14439387, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2457 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2457 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2457 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2457 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2458 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2456 ft_BN_2457

theorem fok_BN_2458 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2458 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2456 fok_BN_2457

theorem fxok_BN_2458 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2458 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2456 fxok_BN_2457

@[expose] def ft_BN_2459 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_2455 ft_BN_2458

theorem fok_BN_2459 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2459 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2455 fok_BN_2458

theorem fxok_BN_2459 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2459 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2455 fxok_BN_2458

@[expose] def ft_BN_2460 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2454 ft_BN_2459

theorem fok_BN_2460 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2460 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2454 fok_BN_2459

theorem fxok_BN_2460 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2460 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2454 fxok_BN_2459

@[expose] def ft_BN_2461 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2451 ft_BN_2460

theorem fok_BN_2461 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2461 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2451 fok_BN_2460

theorem fxok_BN_2461 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2461 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2451 fxok_BN_2460

@[expose] def ft_BN_2462 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2444 ft_BN_2461

theorem fok_BN_2462 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2462 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2444 fok_BN_2461

theorem fxok_BN_2462 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2462 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2444 fxok_BN_2461

@[expose] def ft_BN_2463 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_2437 ft_BN_2462

theorem fok_BN_2463 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2463 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2437 fok_BN_2462

theorem fxok_BN_2463 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2463 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2437 fxok_BN_2462

@[expose] def ft_BN_2464 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_2414 ft_BN_2463

theorem fok_BN_2464 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2464 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2414 fok_BN_2463

theorem fxok_BN_2464 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2464 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2414 fxok_BN_2463

end BerryEsseen.Data.Finite12To14.Floor12

end

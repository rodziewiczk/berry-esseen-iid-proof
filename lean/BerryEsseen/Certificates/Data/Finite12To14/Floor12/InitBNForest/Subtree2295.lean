module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2295. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_2245 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk) .leafOk)) (.split 2 ⟨false, 1127, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)))

theorem fok_BN_2245 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2245 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2245 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2245 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2246 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_2246 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2246 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2246 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2246 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2247 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2245 ft_BN_2246

theorem fok_BN_2247 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2247 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2245 fok_BN_2246

theorem fxok_BN_2247 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2247 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2245 fxok_BN_2246

@[expose] def ft_BN_2248 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk)) .leafOk)) .leafOk)

theorem fok_BN_2248 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2248 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2248 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2248 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2249 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2249 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2249 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2249 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2249 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2250 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2250 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2250 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2250 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2250 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2251 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2249 ft_BN_2250

theorem fok_BN_2251 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2251 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2249 fok_BN_2250

theorem fxok_BN_2251 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2251 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2249 fxok_BN_2250

@[expose] def ft_BN_2252 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2248 ft_BN_2251

theorem fok_BN_2252 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2252 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2248 fok_BN_2251

theorem fxok_BN_2252 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2252 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2248 fxok_BN_2251

@[expose] def ft_BN_2253 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk)

theorem fok_BN_2253 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2253 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2253 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2253 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2254 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2254 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2254 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2254 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2254 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2255 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_2255 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2255 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2255 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2255 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2256 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2254 ft_BN_2255

theorem fok_BN_2256 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2256 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2254 fok_BN_2255

theorem fxok_BN_2256 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2256 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2254 fxok_BN_2255

@[expose] def ft_BN_2257 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2253 ft_BN_2256

theorem fok_BN_2257 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2257 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2253 fok_BN_2256

theorem fxok_BN_2257 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2257 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2253 fxok_BN_2256

@[expose] def ft_BN_2258 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2252 ft_BN_2257

theorem fok_BN_2258 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2258 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2252 fok_BN_2257

theorem fxok_BN_2258 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2258 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2252 fxok_BN_2257

@[expose] def ft_BN_2259 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2247 ft_BN_2258

theorem fok_BN_2259 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2259 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2247 fok_BN_2258

theorem fxok_BN_2259 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2259 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2247 fxok_BN_2258

@[expose] def ft_BN_2260 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_2260 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2260 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2260 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2260 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2261 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk)) .leafOk))

theorem fok_BN_2261 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2261 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2261 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2261 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2262 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2260 ft_BN_2261

theorem fok_BN_2262 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2262 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2260 fok_BN_2261

theorem fxok_BN_2262 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2262 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2260 fxok_BN_2261

@[expose] def ft_BN_2263 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafOk)

theorem fok_BN_2263 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2263 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2263 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2263 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2264 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2264 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2264 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2264 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2264 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2265 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2265 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2265 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2265 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2265 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2266 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2264 ft_BN_2265

theorem fok_BN_2266 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2266 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2264 fok_BN_2265

theorem fxok_BN_2266 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2266 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2264 fxok_BN_2265

@[expose] def ft_BN_2267 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2263 ft_BN_2266

theorem fok_BN_2267 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2267 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2263 fok_BN_2266

theorem fxok_BN_2267 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2267 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2263 fxok_BN_2266

@[expose] def ft_BN_2268 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk) .leafOk) .leafOk))

theorem fok_BN_2268 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2268 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2268 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2268 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2269 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2267 ft_BN_2268

theorem fok_BN_2269 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2269 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2267 fok_BN_2268

theorem fxok_BN_2269 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2269 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2267 fxok_BN_2268

@[expose] def ft_BN_2270 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2262 ft_BN_2269

theorem fok_BN_2270 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2270 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2262 fok_BN_2269

theorem fxok_BN_2270 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2270 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2262 fxok_BN_2269

@[expose] def ft_BN_2271 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2259 ft_BN_2270

theorem fok_BN_2271 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2271 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2259 fok_BN_2270

theorem fxok_BN_2271 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2271 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2259 fxok_BN_2270

@[expose] def ft_BN_2272 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_2272 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2272 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2272 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2272 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2273 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_2273 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2273 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2273 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2273 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2274 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_2274 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2274 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2274 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2274 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2275 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2275 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2275 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2275 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2275 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2276 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2274 ft_BN_2275

theorem fok_BN_2276 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2276 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2274 fok_BN_2275

theorem fxok_BN_2276 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2276 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2274 fxok_BN_2275

@[expose] def ft_BN_2277 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ .leafEmpty .leafOk)

theorem fok_BN_2277 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2277 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2277 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2277 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2278 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2276 ft_BN_2277

theorem fok_BN_2278 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2278 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2276 fok_BN_2277

theorem fxok_BN_2278 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2278 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2276 fxok_BN_2277

@[expose] def ft_BN_2279 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2273 ft_BN_2278

theorem fok_BN_2279 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2279 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2273 fok_BN_2278

theorem fxok_BN_2279 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2279 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2273 fxok_BN_2278

@[expose] def ft_BN_2280 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2272 ft_BN_2279

theorem fok_BN_2280 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2280 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2272 fok_BN_2279

theorem fxok_BN_2280 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2280 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2272 fxok_BN_2279

@[expose] def ft_BN_2281 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1173, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk .leafOk))))

theorem fok_BN_2281 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2281 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2281 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2281 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2282 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafOk))

theorem fok_BN_2282 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2282 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2282 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2282 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2283 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2281 ft_BN_2282

theorem fok_BN_2283 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2283 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2281 fok_BN_2282

theorem fxok_BN_2283 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2283 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2281 fxok_BN_2282

@[expose] def ft_BN_2284 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_2284 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2284 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2284 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2284 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2285 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_2285 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2285 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2285 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2285 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2286 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2284 ft_BN_2285

theorem fok_BN_2286 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2286 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2284 fok_BN_2285

theorem fxok_BN_2286 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2286 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2284 fxok_BN_2285

@[expose] def ft_BN_2287 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2287 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2287 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2287 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2287 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2288 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2288 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2288 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2288 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2288 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2289 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2287 ft_BN_2288

theorem fok_BN_2289 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2289 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2287 fok_BN_2288

theorem fxok_BN_2289 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2289 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2287 fxok_BN_2288

@[expose] def ft_BN_2290 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_2290 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2290 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2290 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2290 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2291 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2289 ft_BN_2290

theorem fok_BN_2291 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2291 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2289 fok_BN_2290

theorem fxok_BN_2291 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2291 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2289 fxok_BN_2290

@[expose] def ft_BN_2292 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2286 ft_BN_2291

theorem fok_BN_2292 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2292 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2286 fok_BN_2291

theorem fxok_BN_2292 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2292 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2286 fxok_BN_2291

@[expose] def ft_BN_2293 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2283 ft_BN_2292

theorem fok_BN_2293 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2293 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2283 fok_BN_2292

theorem fxok_BN_2293 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2293 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2283 fxok_BN_2292

@[expose] def ft_BN_2294 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2280 ft_BN_2293

theorem fok_BN_2294 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2294 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2280 fok_BN_2293

theorem fxok_BN_2294 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2294 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2280 fxok_BN_2293

@[expose] def ft_BN_2295 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_2271 ft_BN_2294

theorem fok_BN_2295 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2295 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2271 fok_BN_2294

theorem fxok_BN_2295 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2295 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2271 fxok_BN_2294

end BerryEsseen.Data.Finite12To14.Floor12

end

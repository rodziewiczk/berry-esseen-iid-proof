module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2244. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_2182 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_2182 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2182 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2182 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2182 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2183 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk))

theorem fok_BN_2183 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2183 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2183 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2183 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2184 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2182 ft_BN_2183

theorem fok_BN_2184 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2184 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2182 fok_BN_2183

theorem fxok_BN_2184 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2184 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2182 fxok_BN_2183

@[expose] def ft_BN_2185 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2185 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2185 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2185 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2185 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2186 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2186 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2186 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2186 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2186 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2187 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2185 ft_BN_2186

theorem fok_BN_2187 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2187 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2185 fok_BN_2186

theorem fxok_BN_2187 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2187 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2185 fxok_BN_2186

@[expose] def ft_BN_2188 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2188 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2188 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2188 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2188 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2189 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2189 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2189 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2189 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2189 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2190 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2188 ft_BN_2189

theorem fok_BN_2190 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2190 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2188 fok_BN_2189

theorem fxok_BN_2190 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2190 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2188 fxok_BN_2189

@[expose] def ft_BN_2191 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2187 ft_BN_2190

theorem fok_BN_2191 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2191 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2187 fok_BN_2190

theorem fxok_BN_2191 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2191 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2187 fxok_BN_2190

@[expose] def ft_BN_2192 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2192 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2192 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2192 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2192 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2193 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2193 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2193 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2193 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2193 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2194 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2192 ft_BN_2193

theorem fok_BN_2194 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2194 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2192 fok_BN_2193

theorem fxok_BN_2194 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2194 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2192 fxok_BN_2193

@[expose] def ft_BN_2195 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_2195 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2195 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2195 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2195 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2196 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2194 ft_BN_2195

theorem fok_BN_2196 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2196 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2194 fok_BN_2195

theorem fxok_BN_2196 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2196 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2194 fxok_BN_2195

@[expose] def ft_BN_2197 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2191 ft_BN_2196

theorem fok_BN_2197 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2197 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2191 fok_BN_2196

theorem fxok_BN_2197 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2197 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2191 fxok_BN_2196

@[expose] def ft_BN_2198 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2184 ft_BN_2197

theorem fok_BN_2198 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2198 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2184 fok_BN_2197

theorem fxok_BN_2198 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2198 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2184 fxok_BN_2197

@[expose] def ft_BN_2199 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_2199 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2199 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2199 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2199 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2200 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2200 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2200 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2200 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2200 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2201 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2199 ft_BN_2200

theorem fok_BN_2201 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2201 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2199 fok_BN_2200

theorem fxok_BN_2201 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2201 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2199 fxok_BN_2200

@[expose] def ft_BN_2202 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1173, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)))

theorem fok_BN_2202 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2202 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2202 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2202 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2203 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2201 ft_BN_2202

theorem fok_BN_2203 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2203 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2201 fok_BN_2202

theorem fxok_BN_2203 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2203 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2201 fxok_BN_2202

@[expose] def ft_BN_2204 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_2204 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2204 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2204 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2204 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2205 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14728249, 32000000⟩ .leafEmpty (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafEmpty))))

theorem fok_BN_2205 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2205 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2205 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2205 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2206 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2204 ft_BN_2205

theorem fok_BN_2206 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2206 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2204 fok_BN_2205

theorem fxok_BN_2206 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2206 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2204 fxok_BN_2205

@[expose] def ft_BN_2207 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2207 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2207 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2207 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2207 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2208 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2208 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2208 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2208 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2208 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2209 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2207 ft_BN_2208

theorem fok_BN_2209 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2209 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2207 fok_BN_2208

theorem fxok_BN_2209 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2209 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2207 fxok_BN_2208

@[expose] def ft_BN_2210 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2206 ft_BN_2209

theorem fok_BN_2210 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2210 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2206 fok_BN_2209

theorem fxok_BN_2210 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2210 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2206 fxok_BN_2209

@[expose] def ft_BN_2211 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_2211 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2211 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2211 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2211 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2212 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafEmpty)) .leafOk))

theorem fok_BN_2212 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2212 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2212 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2212 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2213 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2211 ft_BN_2212

theorem fok_BN_2213 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2213 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2211 fok_BN_2212

theorem fxok_BN_2213 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2213 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2211 fxok_BN_2212

@[expose] def ft_BN_2214 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2214 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2214 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2214 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2214 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2215 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2215 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2215 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2215 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2215 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2216 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2214 ft_BN_2215

theorem fok_BN_2216 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2216 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2214 fok_BN_2215

theorem fxok_BN_2216 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2216 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2214 fxok_BN_2215

@[expose] def ft_BN_2217 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2213 ft_BN_2216

theorem fok_BN_2217 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2217 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2213 fok_BN_2216

theorem fxok_BN_2217 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2217 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2213 fxok_BN_2216

@[expose] def ft_BN_2218 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2210 ft_BN_2217

theorem fok_BN_2218 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2218 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2210 fok_BN_2217

theorem fxok_BN_2218 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2218 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2210 fxok_BN_2217

@[expose] def ft_BN_2219 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2203 ft_BN_2218

theorem fok_BN_2219 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2219 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2203 fok_BN_2218

theorem fxok_BN_2219 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2219 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2203 fxok_BN_2218

@[expose] def ft_BN_2220 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2198 ft_BN_2219

theorem fok_BN_2220 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2220 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2198 fok_BN_2219

theorem fxok_BN_2220 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2220 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2198 fxok_BN_2219

@[expose] def ft_BN_2221 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_2221 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2221 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2221 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2221 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2222 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14728249, 32000000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_2222 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2222 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2222 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2222 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2223 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafEmpty) .leafOk)))

theorem fok_BN_2223 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2223 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2223 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2223 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2224 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2224 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2224 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2224 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2224 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2225 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2223 ft_BN_2224

theorem fok_BN_2225 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2225 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2223 fok_BN_2224

theorem fxok_BN_2225 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2225 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2223 fxok_BN_2224

@[expose] def ft_BN_2226 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2222 ft_BN_2225

theorem fok_BN_2226 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2226 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2222 fok_BN_2225

theorem fxok_BN_2226 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2226 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2222 fxok_BN_2225

@[expose] def ft_BN_2227 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2221 ft_BN_2226

theorem fok_BN_2227 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2227 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2221 fok_BN_2226

theorem fxok_BN_2227 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2227 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2221 fxok_BN_2226

@[expose] def ft_BN_2228 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_2228 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2228 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2228 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2228 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2229 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ .leafEmpty .leafOk)))

theorem fok_BN_2229 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2229 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2229 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2229 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2230 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2228 ft_BN_2229

theorem fok_BN_2230 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2230 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2228 fok_BN_2229

theorem fxok_BN_2230 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2230 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2228 fxok_BN_2229

@[expose] def ft_BN_2231 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_2231 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2231 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2231 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2231 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2232 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2232 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2232 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2232 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2232 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2233 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2231 ft_BN_2232

theorem fok_BN_2233 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2233 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2231 fok_BN_2232

theorem fxok_BN_2233 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2233 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2231 fxok_BN_2232

@[expose] def ft_BN_2234 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafEmpty .leafOk))

theorem fok_BN_2234 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2234 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2234 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2234 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2235 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2233 ft_BN_2234

theorem fok_BN_2235 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2235 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2233 fok_BN_2234

theorem fxok_BN_2235 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2235 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2233 fxok_BN_2234

@[expose] def ft_BN_2236 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_2236 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2236 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2236 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2236 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2237 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_2237 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2237 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2237 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2237 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2238 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2236 ft_BN_2237

theorem fok_BN_2238 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2238 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2236 fok_BN_2237

theorem fxok_BN_2238 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2238 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2236 fxok_BN_2237

@[expose] def ft_BN_2239 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 14439387, 64000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_2239 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2239 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2239 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2239 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2240 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2238 ft_BN_2239

theorem fok_BN_2240 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2240 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2238 fok_BN_2239

theorem fxok_BN_2240 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2240 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2238 fxok_BN_2239

@[expose] def ft_BN_2241 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2235 ft_BN_2240

theorem fok_BN_2241 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2241 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2235 fok_BN_2240

theorem fxok_BN_2241 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2241 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2235 fxok_BN_2240

@[expose] def ft_BN_2242 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2230 ft_BN_2241

theorem fok_BN_2242 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2242 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2230 fok_BN_2241

theorem fxok_BN_2242 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2242 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2230 fxok_BN_2241

@[expose] def ft_BN_2243 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2227 ft_BN_2242

theorem fok_BN_2243 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2243 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2227 fok_BN_2242

theorem fxok_BN_2243 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2243 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2227 fxok_BN_2242

@[expose] def ft_BN_2244 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_2220 ft_BN_2243

theorem fok_BN_2244 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2244 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2220 fok_BN_2243

theorem fxok_BN_2244 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2244 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2220 fxok_BN_2243

end BerryEsseen.Data.Finite12To14.Floor12

end

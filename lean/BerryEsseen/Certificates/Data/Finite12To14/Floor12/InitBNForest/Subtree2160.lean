module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2160. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_2142 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty (.split 2 ⟨false, 115, 256⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty (.split 2 ⟨false, 115, 256⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty)))

theorem fok_BN_2142 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2142 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2142 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2142 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2143 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2143 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2143 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2143 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2143 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2144 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk))

theorem fok_BN_2144 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2144 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2144 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2144 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2145 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 367, 320⟩ .leafEmpty .leafOk)))

theorem fok_BN_2145 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2145 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2145 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_2145 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2146 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)

theorem fok_BN_2146 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2146 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2146 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2146 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2147 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_2145 ft_BN_2146

theorem fok_BN_2147 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2147 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2145 fok_BN_2146

theorem fxok_BN_2147 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2147 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2145 fxok_BN_2146

@[expose] def ft_BN_2148 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2144 ft_BN_2147

theorem fok_BN_2148 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2148 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2144 fok_BN_2147

theorem fxok_BN_2148 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2148 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2144 fxok_BN_2147

@[expose] def ft_BN_2149 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2149 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2149 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2149 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2150 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2148 ft_BN_2149

theorem fok_BN_2150 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2150 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2148 fok_BN_2149

theorem fxok_BN_2150 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2150 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2148 fxok_BN_2149

@[expose] def ft_BN_2151 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_2143 ft_BN_2150

theorem fok_BN_2151 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2151 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2143 fok_BN_2150

theorem fxok_BN_2151 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_2151 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2143 fxok_BN_2150

@[expose] def ft_BN_2152 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2152 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2152 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2152 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2153 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_2153 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2153 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2153 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2153 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2154 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7445647, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_2154 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2154 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2154 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2154 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2155 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2153 ft_BN_2154

theorem fok_BN_2155 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2155 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2153 fok_BN_2154

theorem fxok_BN_2155 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2155 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2153 fxok_BN_2154

@[expose] def ft_BN_2156 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_2152 ft_BN_2155

theorem fok_BN_2156 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2156 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2152 fok_BN_2155

theorem fxok_BN_2156 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2156 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2152 fxok_BN_2155

@[expose] def ft_BN_2157 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_2151 ft_BN_2156

theorem fok_BN_2157 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2157 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2151 fok_BN_2156

theorem fxok_BN_2157 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2157 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2151 fxok_BN_2156

@[expose] def ft_BN_2158 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_2142 ft_BN_2157

theorem fok_BN_2158 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2158 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2142 fok_BN_2157

theorem fxok_BN_2158 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2158 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2142 fxok_BN_2157

@[expose] def ft_BN_2159 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2159 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2159 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2159 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2159 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2160 : FiniteInitTree4 := .split 2 ⟨false, 299, 640⟩ ft_BN_2158 ft_BN_2159

theorem fok_BN_2160 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2160 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2158 fok_BN_2159

theorem fxok_BN_2160 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2160 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2158 fxok_BN_2159

end BerryEsseen.Data.Finite12To14.Floor12

end

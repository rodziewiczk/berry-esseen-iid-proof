module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2074. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1976 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1976 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1976 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1976 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1976 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1977 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1977 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1977 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1977 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1977 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1978 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_1978 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1978 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1978 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1978 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1979 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_1979 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1979 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1979 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1979 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1980 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty)) .leafOk) (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafEmpty))))))

theorem fok_BN_1980 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1980 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1980 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1980 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1981 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1979 ft_BN_1980

theorem fok_BN_1981 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1981 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1979 fok_BN_1980

theorem fxok_BN_1981 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1981 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1979 fxok_BN_1980

@[expose] def ft_BN_1982 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_1978 ft_BN_1981

theorem fok_BN_1982 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1982 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1978 fok_BN_1981

theorem fxok_BN_1982 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1982 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1978 fxok_BN_1981

@[expose] def ft_BN_1983 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_1977 ft_BN_1982

theorem fok_BN_1983 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1983 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1977 fok_BN_1982

theorem fxok_BN_1983 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1983 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1977 fxok_BN_1982

@[expose] def ft_BN_1984 : FiniteInitTree4 :=
  (.split 2 ⟨false, 115, 256⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty .leafOk)) .leafEmpty))))

theorem fok_BN_1984 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1984 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1984 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1984 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1985 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1983 ft_BN_1984

theorem fok_BN_1985 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1985 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1983 fok_BN_1984

theorem fxok_BN_1985 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1985 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1983 fxok_BN_1984

@[expose] def ft_BN_1986 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1976 ft_BN_1985

theorem fok_BN_1986 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1986 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1976 fok_BN_1985

theorem fxok_BN_1986 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1986 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1976 fxok_BN_1985

@[expose] def ft_BN_1987 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1987 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1987 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1987 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1987 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1988 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_1988 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1988 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1988 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1988 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1989 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_1989 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1989 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1989 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1989 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1990 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1988 ft_BN_1989

theorem fok_BN_1990 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1990 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1988 fok_BN_1989

theorem fxok_BN_1990 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1990 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1988 fxok_BN_1989

@[expose] def ft_BN_1991 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1987 ft_BN_1990

theorem fok_BN_1991 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1991 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1987 fok_BN_1990

theorem fxok_BN_1991 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1991 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1987 fxok_BN_1990

@[expose] def ft_BN_1992 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))

theorem fok_BN_1992 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1992 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1992 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1992 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1993 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))))

theorem fok_BN_1993 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1993 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1993 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1993 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1994 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_1992 ft_BN_1993

theorem fok_BN_1994 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1994 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1992 fok_BN_1993

theorem fxok_BN_1994 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1994 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1992 fxok_BN_1993

@[expose] def ft_BN_1995 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk))

theorem fok_BN_1995 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1995 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1995 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1995 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1996 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2277, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2277, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))))

theorem fok_BN_1996 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1996 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1996 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1996 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1997 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_1995 ft_BN_1996

theorem fok_BN_1997 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1997 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1995 fok_BN_1996

theorem fxok_BN_1997 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1997 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1995 fxok_BN_1996

@[expose] def ft_BN_1998 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_1994 ft_BN_1997

theorem fok_BN_1998 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1998 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1994 fok_BN_1997

theorem fxok_BN_1998 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1998 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1994 fxok_BN_1997

@[expose] def ft_BN_1999 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14467377, 32000000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) .leafEmpty))))

theorem fok_BN_1999 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1999 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1999 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1999 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2000 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1998 ft_BN_1999

theorem fok_BN_2000 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_2000 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1998 fok_BN_1999

theorem fxok_BN_2000 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_2000 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1998 fxok_BN_1999

@[expose] def ft_BN_2001 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2001 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2001 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2001 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2001 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2002 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2002 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2002 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2002 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2002 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2003 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2001 ft_BN_2002

theorem fok_BN_2003 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2003 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2001 fok_BN_2002

theorem fxok_BN_2003 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2003 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2001 fxok_BN_2002

@[expose] def ft_BN_2004 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2004 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2004 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2004 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2004 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2005 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2005 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2005 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2005 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2005 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2006 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2004 ft_BN_2005

theorem fok_BN_2006 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2006 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2004 fok_BN_2005

theorem fxok_BN_2006 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2006 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2004 fxok_BN_2005

@[expose] def ft_BN_2007 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2003 ft_BN_2006

theorem fok_BN_2007 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2007 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2003 fok_BN_2006

theorem fxok_BN_2007 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2007 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2003 fxok_BN_2006

@[expose] def ft_BN_2008 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_2000 ft_BN_2007

theorem fok_BN_2008 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2008 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2000 fok_BN_2007

theorem fxok_BN_2008 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2008 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2000 fxok_BN_2007

@[expose] def ft_BN_2009 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1991 ft_BN_2008

theorem fok_BN_2009 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2009 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1991 fok_BN_2008

theorem fxok_BN_2009 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2009 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1991 fxok_BN_2008

@[expose] def ft_BN_2010 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty))))))

theorem fok_BN_2010 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2010 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2010 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2010 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2011 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14467377, 32000000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14467377, 32000000⟩ .leafEmpty (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty)))))

theorem fok_BN_2011 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_2011 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2011 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_2011 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2012 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_2012 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2012 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2012 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2012 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2013 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))

theorem fok_BN_2013 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2013 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2013 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2013 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2014 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2323, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2323, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))))

theorem fok_BN_2014 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2014 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2014 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2014 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2015 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2013 ft_BN_2014

theorem fok_BN_2015 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2015 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2013 fok_BN_2014

theorem fxok_BN_2015 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2015 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2013 fxok_BN_2014

@[expose] def ft_BN_2016 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk))

theorem fok_BN_2016 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2016 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2016 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2016 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2017 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2369, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2369, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))))

theorem fok_BN_2017 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2017 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2017 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2017 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2018 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2016 ft_BN_2017

theorem fok_BN_2018 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2018 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2016 fok_BN_2017

theorem fxok_BN_2018 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2018 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2016 fxok_BN_2017

@[expose] def ft_BN_2019 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2015 ft_BN_2018

theorem fok_BN_2019 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2019 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2015 fok_BN_2018

theorem fxok_BN_2019 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2019 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2015 fxok_BN_2018

@[expose] def ft_BN_2020 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2012 ft_BN_2019

theorem fok_BN_2020 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2020 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2012 fok_BN_2019

theorem fxok_BN_2020 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2020 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2012 fxok_BN_2019

@[expose] def ft_BN_2021 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_2011 ft_BN_2020

theorem fok_BN_2021 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2021 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2011 fok_BN_2020

theorem fxok_BN_2021 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2021 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2011 fxok_BN_2020

@[expose] def ft_BN_2022 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2010 ft_BN_2021

theorem fok_BN_2022 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2022 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2010 fok_BN_2021

theorem fxok_BN_2022 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2022 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2010 fxok_BN_2021

@[expose] def ft_BN_2023 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2009 ft_BN_2022

theorem fok_BN_2023 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2023 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2009 fok_BN_2022

theorem fxok_BN_2023 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2023 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2009 fxok_BN_2022

@[expose] def ft_BN_2024 : FiniteInitTree4 :=
  (.split 2 ⟨false, 115, 256⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 12800000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty))))

theorem fok_BN_2024 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2024 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2024 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2024 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2025 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_2023 ft_BN_2024

theorem fok_BN_2025 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2025 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2023 fok_BN_2024

theorem fxok_BN_2025 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_2025 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2023 fxok_BN_2024

@[expose] def ft_BN_2026 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1127, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) .leafOk))))

theorem fok_BN_2026 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2026 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2026 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2026 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2027 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_2027 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2027 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2027 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2027 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2028 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ .leafOk .leafOk)

theorem fok_BN_2028 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2028 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2028 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2028 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2029 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2027 ft_BN_2028

theorem fok_BN_2029 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2029 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2027 fok_BN_2028

theorem fxok_BN_2029 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2029 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2027 fxok_BN_2028

@[expose] def ft_BN_2030 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_2026 ft_BN_2029

theorem fok_BN_2030 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2030 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2026 fok_BN_2029

theorem fxok_BN_2030 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2030 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2026 fxok_BN_2029

@[expose] def ft_BN_2031 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2031 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2031 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2031 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2031 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2032 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_2032 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2032 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2032 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2032 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2033 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2031 ft_BN_2032

theorem fok_BN_2033 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2033 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2031 fok_BN_2032

theorem fxok_BN_2033 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2033 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2031 fxok_BN_2032

@[expose] def ft_BN_2034 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1127, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) .leafOk) .leafOk) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_2034 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2034 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2034 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2034 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2035 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2033 ft_BN_2034

theorem fok_BN_2035 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2035 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2033 fok_BN_2034

theorem fxok_BN_2035 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2035 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2033 fxok_BN_2034

@[expose] def ft_BN_2036 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2231, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2036 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2036 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2036 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2036 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2037 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2037 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2037 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2037 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2037 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2038 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2036 ft_BN_2037

theorem fok_BN_2038 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2038 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2036 fok_BN_2037

theorem fxok_BN_2038 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2038 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2036 fxok_BN_2037

@[expose] def ft_BN_2039 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2039 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2039 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2039 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2039 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2040 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2277, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2040 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2040 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2040 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2040 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2041 : FiniteInitTree4 := .split 2 ⟨false, 1127, 2560⟩ ft_BN_2039 ft_BN_2040

theorem fok_BN_2041 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2041 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2039 fok_BN_2040

theorem fxok_BN_2041 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2041 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 1127, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1127, 2560⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2039 fxok_BN_2040

@[expose] def ft_BN_2042 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2038 ft_BN_2041

theorem fok_BN_2042 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2042 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2038 fok_BN_2041

theorem fxok_BN_2042 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2042 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2038 fxok_BN_2041

@[expose] def ft_BN_2043 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_2035 ft_BN_2042

theorem fok_BN_2043 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2043 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2035 fok_BN_2042

theorem fxok_BN_2043 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2043 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2035 fxok_BN_2042

@[expose] def ft_BN_2044 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2030 ft_BN_2043

theorem fok_BN_2044 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2044 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2030 fok_BN_2043

theorem fxok_BN_2044 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2044 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2030 fxok_BN_2043

@[expose] def ft_BN_2045 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk) .leafOk))))

theorem fok_BN_2045 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2045 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2045 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2045 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2046 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_2046 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2046 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2046 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2046 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2047 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_2045 ft_BN_2046

theorem fok_BN_2047 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2047 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2045 fok_BN_2046

theorem fxok_BN_2047 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2047 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2045 fxok_BN_2046

@[expose] def ft_BN_2048 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafEmpty (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_2048 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2048 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2048 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2048 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2049 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2049 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2049 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2049 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2049 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2050 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2050 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2050 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2050 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2050 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2051 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2049 ft_BN_2050

theorem fok_BN_2051 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2051 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2049 fok_BN_2050

theorem fxok_BN_2051 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2051 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2049 fxok_BN_2050

@[expose] def ft_BN_2052 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2048 ft_BN_2051

theorem fok_BN_2052 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2052 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2048 fok_BN_2051

theorem fxok_BN_2052 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2052 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2048 fxok_BN_2051

@[expose] def ft_BN_2053 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_2053 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2053 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2053 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2053 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2054 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2323, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2054 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2054 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2054 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2054 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2055 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafEmpty) .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk (.split 2 ⟨false, 2369, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_2055 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2055 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2055 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2055 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2056 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2054 ft_BN_2055

theorem fok_BN_2056 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2056 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2054 fok_BN_2055

theorem fxok_BN_2056 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2056 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2054 fxok_BN_2055

@[expose] def ft_BN_2057 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_2053 ft_BN_2056

theorem fok_BN_2057 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2057 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2053 fok_BN_2056

theorem fxok_BN_2057 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2057 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2053 fxok_BN_2056

@[expose] def ft_BN_2058 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_2052 ft_BN_2057

theorem fok_BN_2058 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2058 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2052 fok_BN_2057

theorem fxok_BN_2058 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2058 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2052 fxok_BN_2057

@[expose] def ft_BN_2059 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2047 ft_BN_2058

theorem fok_BN_2059 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2059 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2047 fok_BN_2058

theorem fxok_BN_2059 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2059 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2047 fxok_BN_2058

@[expose] def ft_BN_2060 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2044 ft_BN_2059

theorem fok_BN_2060 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2060 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2044 fok_BN_2059

theorem fxok_BN_2060 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2060 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2044 fxok_BN_2059

@[expose] def ft_BN_2061 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7315211, 16000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1127, 2560⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_2061 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2061 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2061 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2061 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2062 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 14597813, 32000000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_2062 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2062 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2062 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2062 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2063 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2063 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2063 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2063 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2063 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2064 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_2064 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2064 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2064 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2064 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2065 : FiniteInitTree4 := .split 2 ⟨false, 1173, 2560⟩ ft_BN_2063 ft_BN_2064

theorem fok_BN_2065 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2065 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2063 fok_BN_2064

theorem fxok_BN_2065 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2065 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 1173, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 1173, 2560⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2063 fxok_BN_2064

@[expose] def ft_BN_2066 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2066 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2066 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2066 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2066 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2067 : FiniteInitTree4 := .split 1 ⟨false, 7066083, 32000000⟩ ft_BN_2065 ft_BN_2066

theorem fok_BN_2067 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2067 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2065 fok_BN_2066

theorem fxok_BN_2067 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_2067 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 7066083, 32000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 7066083, 32000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2065 fxok_BN_2066

@[expose] def ft_BN_2068 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1173, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_2068 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2068 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2068 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2068 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2069 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_2067 ft_BN_2068

theorem fok_BN_2069 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2069 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2067 fok_BN_2068

theorem fxok_BN_2069 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2069 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2067 fxok_BN_2068

@[expose] def ft_BN_2070 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2062 ft_BN_2069

theorem fok_BN_2070 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2070 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2062 fok_BN_2069

theorem fxok_BN_2070 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2070 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2062 fxok_BN_2069

@[expose] def ft_BN_2071 : FiniteInitTree4 := .split 2 ⟨false, 115, 256⟩ ft_BN_2061 ft_BN_2070

theorem fok_BN_2071 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2071 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2061 fok_BN_2070

theorem fxok_BN_2071 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2071 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 115, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 115, 256⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2061 fxok_BN_2070

@[expose] def ft_BN_2072 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_2060 ft_BN_2071

theorem fok_BN_2072 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2072 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2060 fok_BN_2071

theorem fxok_BN_2072 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2072 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2060 fxok_BN_2071

@[expose] def ft_BN_2073 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_2025 ft_BN_2072

theorem fok_BN_2073 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2073 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2025 fok_BN_2072

theorem fxok_BN_2073 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2073 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2025 fxok_BN_2072

@[expose] def ft_BN_2074 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1986 ft_BN_2073

theorem fok_BN_2074 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2074 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1986 fok_BN_2073

theorem fxok_BN_2074 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_2074 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1986 fxok_BN_2073

end BerryEsseen.Data.Finite12To14.Floor12

end

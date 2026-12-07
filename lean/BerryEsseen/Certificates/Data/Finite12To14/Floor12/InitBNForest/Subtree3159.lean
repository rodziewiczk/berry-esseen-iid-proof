module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 3159. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_3111 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk))))

theorem fok_BN_3111 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3111 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3111 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3111 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3112 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_3112 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3112 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3112 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3112 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3113 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3111 ft_BN_3112

theorem fok_BN_3113 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3113 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3111 fok_BN_3112

theorem fxok_BN_3113 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3113 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3111 fxok_BN_3112

@[expose] def ft_BN_3114 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3114 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3114 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3114 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3114 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3115 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3113 ft_BN_3114

theorem fok_BN_3115 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3115 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3113 fok_BN_3114

theorem fxok_BN_3115 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3115 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3113 fxok_BN_3114

@[expose] def ft_BN_3116 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk))))

theorem fok_BN_3116 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3116 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3116 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3116 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3117 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_3117 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3117 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3117 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3117 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3118 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3116 ft_BN_3117

theorem fok_BN_3118 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3118 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3116 fok_BN_3117

theorem fxok_BN_3118 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3118 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3116 fxok_BN_3117

@[expose] def ft_BN_3119 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3119 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3119 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3119 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3119 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3120 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 179, 160⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk)) .leafEmpty)))

theorem fok_BN_3120 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3120 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3120 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3120 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3121 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3119 ft_BN_3120

theorem fok_BN_3121 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3121 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3119 fok_BN_3120

theorem fxok_BN_3121 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3121 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3119 fxok_BN_3120

@[expose] def ft_BN_3122 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3118 ft_BN_3121

theorem fok_BN_3122 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3122 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3118 fok_BN_3121

theorem fxok_BN_3122 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3122 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3118 fxok_BN_3121

@[expose] def ft_BN_3123 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_3115 ft_BN_3122

theorem fok_BN_3123 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3123 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3115 fok_BN_3122

theorem fxok_BN_3123 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3123 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3115 fxok_BN_3122

@[expose] def ft_BN_3124 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk)))

theorem fok_BN_3124 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3124 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3124 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3124 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3125 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)) (.split 2 ⟨false, 391, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_3125 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3125 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3125 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3125 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3126 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7576083, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk))

theorem fok_BN_3126 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3126 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3126 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3126 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3127 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_3125 ft_BN_3126

theorem fok_BN_3127 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3127 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3125 fok_BN_3126

theorem fxok_BN_3127 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3127 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3125 fxok_BN_3126

@[expose] def ft_BN_3128 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3124 ft_BN_3127

theorem fok_BN_3128 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3128 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3124 fok_BN_3127

theorem fxok_BN_3128 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3128 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3124 fxok_BN_3127

@[expose] def ft_BN_3129 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk))) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_3129 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3129 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3129 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3129 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3130 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_3130 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3130 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3130 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3130 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3131 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 1502173, 3200000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_3131 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3131 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3131 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3131 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3132 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_3132 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3132 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3132 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3132 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3133 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_3131 ft_BN_3132

theorem fok_BN_3133 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3133 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3131 fok_BN_3132

theorem fxok_BN_3133 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3133 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3131 fxok_BN_3132

@[expose] def ft_BN_3134 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_3130 ft_BN_3133

theorem fok_BN_3134 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3134 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3130 fok_BN_3133

theorem fxok_BN_3134 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3134 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3130 fxok_BN_3133

@[expose] def ft_BN_3135 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 437, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7576083, 16000000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)))))

theorem fok_BN_3135 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3135 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3135 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3135 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3136 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_3134 ft_BN_3135

theorem fok_BN_3136 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3136 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3134 fok_BN_3135

theorem fxok_BN_3136 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3136 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3134 fxok_BN_3135

@[expose] def ft_BN_3137 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3129 ft_BN_3136

theorem fok_BN_3137 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3137 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3129 fok_BN_3136

theorem fxok_BN_3137 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3137 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3129 fxok_BN_3136

@[expose] def ft_BN_3138 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3128 ft_BN_3137

theorem fok_BN_3138 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3138 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3128 fok_BN_3137

theorem fxok_BN_3138 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3138 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3128 fxok_BN_3137

@[expose] def ft_BN_3139 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3139 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3139 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3139 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3139 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3140 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty))

theorem fok_BN_3140 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3140 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3140 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3140 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3141 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_3141 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3141 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3141 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3141 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3142 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

theorem fok_BN_3142 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3142 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3142 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3142 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3143 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_3141 ft_BN_3142

theorem fok_BN_3143 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3143 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3141 fok_BN_3142

theorem fxok_BN_3143 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3143 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3141 fxok_BN_3142

@[expose] def ft_BN_3144 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3140 ft_BN_3143

theorem fok_BN_3144 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3144 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3140 fok_BN_3143

theorem fxok_BN_3144 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3144 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3140 fxok_BN_3143

@[expose] def ft_BN_3145 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3139 ft_BN_3144

theorem fok_BN_3145 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3145 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3139 fok_BN_3144

theorem fxok_BN_3145 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3145 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3139 fxok_BN_3144

@[expose] def ft_BN_3146 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3138 ft_BN_3145

theorem fok_BN_3146 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3146 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3138 fok_BN_3145

theorem fxok_BN_3146 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3146 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3138 fxok_BN_3145

@[expose] def ft_BN_3147 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7641301, 16000000⟩ .leafOk .leafOk)))) .leafOk))

theorem fok_BN_3147 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3147 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3147 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3147 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3148 : FiniteInitTree4 :=
  (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_3148 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3148 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3148 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3148 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3149 : FiniteInitTree4 :=
  (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) .leafOk)))) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_3149 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3149 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3149 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3150 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3148 ft_BN_3149

theorem fok_BN_3150 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3150 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3148 fok_BN_3149

theorem fxok_BN_3150 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3150 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3148 fxok_BN_3149

@[expose] def ft_BN_3151 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3147 ft_BN_3150

theorem fok_BN_3151 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3151 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3147 fok_BN_3150

theorem fxok_BN_3151 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3151 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3147 fxok_BN_3150

@[expose] def ft_BN_3152 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_3152 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3152 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3152 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3153 : FiniteInitTree4 :=
  (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_3153 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3153 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3153 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3153 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3154 : FiniteInitTree4 :=
  (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7706519, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk) .leafOk))) .leafEmpty))

theorem fok_BN_3154 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3154 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3154 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3154 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3155 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3153 ft_BN_3154

theorem fok_BN_3155 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3155 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3153 fok_BN_3154

theorem fxok_BN_3155 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3155 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3153 fxok_BN_3154

@[expose] def ft_BN_3156 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3152 ft_BN_3155

theorem fok_BN_3156 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3156 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3152 fok_BN_3155

theorem fxok_BN_3156 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3156 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3152 fxok_BN_3155

@[expose] def ft_BN_3157 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3151 ft_BN_3156

theorem fok_BN_3157 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3157 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3151 fok_BN_3156

theorem fxok_BN_3157 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3157 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3151 fxok_BN_3156

@[expose] def ft_BN_3158 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_3146 ft_BN_3157

theorem fok_BN_3158 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3158 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3146 fok_BN_3157

theorem fxok_BN_3158 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3158 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3146 fxok_BN_3157

@[expose] def ft_BN_3159 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_3123 ft_BN_3158

theorem fok_BN_3159 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3159 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3123 fok_BN_3158

theorem fxok_BN_3159 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3159 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3123 fxok_BN_3158

end BerryEsseen.Data.Finite12To14.Floor12

end

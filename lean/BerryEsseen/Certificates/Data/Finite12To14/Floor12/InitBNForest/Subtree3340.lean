module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 3340. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_3306 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3306 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3306 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3306 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3306 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3307 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)

theorem fok_BN_3307 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3307 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3307 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3307 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3308 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_3306 ft_BN_3307

theorem fok_BN_3308 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3308 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3306 fok_BN_3307

theorem fxok_BN_3308 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3308 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3306 fxok_BN_3307

@[expose] def ft_BN_3309 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)))

theorem fok_BN_3309 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3309 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3309 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3309 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3310 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3308 ft_BN_3309

theorem fok_BN_3310 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3310 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3308 fok_BN_3309

theorem fxok_BN_3310 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3310 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3308 fxok_BN_3309

@[expose] def ft_BN_3311 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 207, 640⟩ (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3967391, 8000000⟩ .leafOk .leafEmpty) .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_3311 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3311 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3311 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3311 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3312 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_3310 ft_BN_3311

theorem fok_BN_3312 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3312 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3310 fok_BN_3311

theorem fxok_BN_3312 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3312 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3310 fxok_BN_3311

@[expose] def ft_BN_3313 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))

theorem fok_BN_3313 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3313 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3313 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3313 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3314 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 437, 1280⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)))

theorem fok_BN_3314 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3314 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3314 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3314 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3315 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3313 ft_BN_3314

theorem fok_BN_3315 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3315 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3313 fok_BN_3314

theorem fxok_BN_3315 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3315 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3313 fxok_BN_3314

@[expose] def ft_BN_3316 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 207, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafEmpty) .leafOk) .leafEmpty)

theorem fok_BN_3316 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3316 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3316 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3316 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3317 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_3315 ft_BN_3316

theorem fok_BN_3317 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3317 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3315 fok_BN_3316

theorem fxok_BN_3317 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3317 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3315 fxok_BN_3316

@[expose] def ft_BN_3318 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_3312 ft_BN_3317

theorem fok_BN_3318 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3318 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3312 fok_BN_3317

theorem fxok_BN_3318 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3318 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3312 fxok_BN_3317

@[expose] def ft_BN_3319 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk)

theorem fok_BN_3319 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3319 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3319 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3319 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3320 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_3320 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3320 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3320 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3320 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3321 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 483, 1280⟩ .leafEmpty (.split 0 ⟨false, 179, 160⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ .leafEmpty .leafOk) .leafEmpty))

theorem fok_BN_3321 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3321 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3321 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3321 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3322 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_3320 ft_BN_3321

theorem fok_BN_3322 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3322 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3320 fok_BN_3321

theorem fxok_BN_3322 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3322 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3320 fxok_BN_3321

@[expose] def ft_BN_3323 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk))) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty))

theorem fok_BN_3323 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3323 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3323 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3323 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3324 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty))

theorem fok_BN_3324 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3324 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3324 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3324 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3325 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_3323 ft_BN_3324

theorem fok_BN_3325 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3325 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3323 fok_BN_3324

theorem fxok_BN_3325 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3325 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3323 fxok_BN_3324

@[expose] def ft_BN_3326 : FiniteInitTree4 := .split 2 ⟨false, 253, 640⟩ ft_BN_3322 ft_BN_3325

theorem fok_BN_3326 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3326 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3322 fok_BN_3325

theorem fxok_BN_3326 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3326 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3322 fxok_BN_3325

@[expose] def ft_BN_3327 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3319 ft_BN_3326

theorem fok_BN_3327 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3327 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3319 fok_BN_3326

theorem fxok_BN_3327 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3327 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3319 fxok_BN_3326

@[expose] def ft_BN_3328 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_3328 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3328 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3328 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3328 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3329 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_3327 ft_BN_3328

theorem fok_BN_3329 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3329 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3327 fok_BN_3328

theorem fxok_BN_3329 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3329 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3327 fxok_BN_3328

@[expose] def ft_BN_3330 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))

theorem fok_BN_3330 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3330 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3330 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3330 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3331 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_3331 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3331 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3331 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3331 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3332 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk (.split 2 ⟨false, 529, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk (.split 2 ⟨false, 529, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3332 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3332 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3332 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3332 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3333 : FiniteInitTree4 := .split 2 ⟨false, 253, 640⟩ ft_BN_3331 ft_BN_3332

theorem fok_BN_3333 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3333 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3331 fok_BN_3332

theorem fxok_BN_3333 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3333 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3331 fxok_BN_3332

@[expose] def ft_BN_3334 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1600000⟩ ft_BN_3330 ft_BN_3333

theorem fok_BN_3334 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3334 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3330 fok_BN_3333

theorem fxok_BN_3334 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_3334 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3330 fxok_BN_3333

@[expose] def ft_BN_3335 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_3335 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3335 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3335 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_3335 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3336 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_3334 ft_BN_3335

theorem fok_BN_3336 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3336 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3334 fok_BN_3335

theorem fxok_BN_3336 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3336 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3334 fxok_BN_3335

@[expose] def ft_BN_3337 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_3329 ft_BN_3336

theorem fok_BN_3337 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3337 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3329 fok_BN_3336

theorem fxok_BN_3337 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3337 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3329 fxok_BN_3336

@[expose] def ft_BN_3338 : FiniteInitTree4 := .split 2 ⟨false, 23, 64⟩ ft_BN_3318 ft_BN_3337

theorem fok_BN_3338 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3338 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3318 fok_BN_3337

theorem fxok_BN_3338 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3338 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3318 fxok_BN_3337

@[expose] def ft_BN_3339 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

theorem fok_BN_3339 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3339 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3339 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3339 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3340 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_3338 ft_BN_3339

theorem fok_BN_3340 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3340 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3338 fok_BN_3339

theorem fxok_BN_3340 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_3340 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3338 fxok_BN_3339

end BerryEsseen.Data.Finite12To14.Floor12

end

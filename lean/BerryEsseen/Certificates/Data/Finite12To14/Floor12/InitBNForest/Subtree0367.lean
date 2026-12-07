module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 367. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_319 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 23, 640⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 16000000⟩ (.split 2 ⟨false, 69, 1280⟩ .leafOk .leafOk) .leafOk) .leafOk) .leafOk)) (.split 2 ⟨false, 23, 640⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_319 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_319 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_319 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_319 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_320 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 8000000⟩ .leafOk (.split 2 ⟨false, 23, 640⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))

theorem fok_BN_320 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_320 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_320 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_320 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_321 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_319 ft_BN_320

theorem fok_BN_321 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_321 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_319 fok_BN_320

theorem fxok_BN_321 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_321 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_319 fxok_BN_320

@[expose] def ft_BN_322 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_322 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_322 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_322 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_322 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_323 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_323 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_323 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_323 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_323 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_324 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_324 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 640⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_324 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_324 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 640⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_324 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_325 : FiniteInitTree4 := .split 2 ⟨false, 23, 640⟩ ft_BN_323 ft_BN_324

theorem fok_BN_325 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_325 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 640⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_323 fok_BN_324

theorem fxok_BN_325 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_325 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 640⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_323 fxok_BN_324

@[expose] def ft_BN_326 : FiniteInitTree4 := .split 1 ⟨false, 307221, 8000000⟩ ft_BN_322 ft_BN_325

theorem fok_BN_326 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_326 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_322 fok_BN_325

theorem fxok_BN_326 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_326 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_322 fxok_BN_325

@[expose] def ft_BN_327 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 8000000⟩ .leafOk (.split 2 ⟨false, 23, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) .leafOk) .leafOk)))

theorem fok_BN_327 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_327 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_327 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_327 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_328 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_326 ft_BN_327

theorem fok_BN_328 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_328 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_326 fok_BN_327

theorem fxok_BN_328 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_328 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_326 fxok_BN_327

@[expose] def ft_BN_329 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_321 ft_BN_328

theorem fok_BN_329 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_329 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_321 fok_BN_328

theorem fxok_BN_329 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_329 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_321 fxok_BN_328

@[expose] def ft_BN_330 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 640⟩ (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty (.split 2 ⟨false, 23, 256⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))))

theorem fok_BN_330 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_330 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_330 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_330 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_331 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_331 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_331 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_331 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_331 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_332 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk)) (.split 2 ⟨false, 161, 1280⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk))) .leafOk) (.split 3 ⟨false, 3641301, 8000000⟩ .leafOk .leafOk))

theorem fok_BN_332 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_332 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_332 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_332 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_333 : FiniteInitTree4 := .split 2 ⟨false, 69, 640⟩ ft_BN_331 ft_BN_332

theorem fok_BN_333 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_333 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_331 fok_BN_332

theorem fxok_BN_333 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_333 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_331 fxok_BN_332

@[expose] def ft_BN_334 : FiniteInitTree4 := .split 1 ⟨false, 307221, 8000000⟩ ft_BN_330 ft_BN_333

theorem fok_BN_334 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_334 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_330 fok_BN_333

theorem fxok_BN_334 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_334 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_330 fxok_BN_333

@[expose] def ft_BN_335 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 69, 640⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)) (.split 2 ⟨false, 69, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3706519, 8000000⟩ .leafOk .leafOk))))

theorem fok_BN_335 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_335 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_335 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_335 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_336 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_334 ft_BN_335

theorem fok_BN_336 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_336 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_334 fok_BN_335

theorem fxok_BN_336 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_336 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_334 fxok_BN_335

@[expose] def ft_BN_337 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 640⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 3641301, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_337 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_337 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_337 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_337 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_338 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk (.split 2 ⟨false, 23, 256⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk (.split 2 ⟨false, 23, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_338 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_338 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_338 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_338 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_339 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk (.split 2 ⟨false, 161, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_339 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_339 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_339 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_339 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_340 : FiniteInitTree4 := .split 2 ⟨false, 69, 640⟩ ft_BN_338 ft_BN_339

theorem fok_BN_340 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_340 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_338 fok_BN_339

theorem fxok_BN_340 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_340 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_338 fxok_BN_339

@[expose] def ft_BN_341 : FiniteInitTree4 := .split 1 ⟨false, 307221, 8000000⟩ ft_BN_337 ft_BN_340

theorem fok_BN_341 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_341 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_337 fok_BN_340

theorem fxok_BN_341 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_341 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_337 fxok_BN_340

@[expose] def ft_BN_342 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_342 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_342 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_342 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_342 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_343 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))

theorem fok_BN_343 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_343 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_343 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_343 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_344 : FiniteInitTree4 := .split 1 ⟨false, 307221, 8000000⟩ ft_BN_342 ft_BN_343

theorem fok_BN_344 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_344 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_342 fok_BN_343

theorem fxok_BN_344 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_344 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 8000000⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_342 fxok_BN_343

@[expose] def ft_BN_345 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_341 ft_BN_344

theorem fok_BN_345 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_345 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_341 fok_BN_344

theorem fxok_BN_345 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_345 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_341 fxok_BN_344

@[expose] def ft_BN_346 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_336 ft_BN_345

theorem fok_BN_346 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_346 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_336 fok_BN_345

theorem fxok_BN_346 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_346 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_336 fxok_BN_345

@[expose] def ft_BN_347 : FiniteInitTree4 := .split 2 ⟨false, 23, 320⟩ ft_BN_329 ft_BN_346

theorem fok_BN_347 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_347 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_329 fok_BN_346

theorem fxok_BN_347 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_347 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_329 fxok_BN_346

@[expose] def ft_BN_348 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_348 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_348 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_348 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_348 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_349 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 69, 640⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_349 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_349 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_349 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_349 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_350 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 69, 640⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_350 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_350 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_350 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_350 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_351 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_349 ft_BN_350

theorem fok_BN_351 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_351 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_349 fok_BN_350

theorem fxok_BN_351 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_351 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_349 fxok_BN_350

@[expose] def ft_BN_352 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_352 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_352 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_352 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_352 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_353 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_353 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_353 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_353 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_353 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_354 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_354 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_354 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_354 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_354 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_355 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_353 ft_BN_354

theorem fok_BN_355 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_355 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_353 fok_BN_354

theorem fxok_BN_355 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_355 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_353 fxok_BN_354

@[expose] def ft_BN_356 : FiniteInitTree4 := .split 2 ⟨false, 69, 640⟩ ft_BN_352 ft_BN_355

theorem fok_BN_356 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_356 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_352 fok_BN_355

theorem fxok_BN_356 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_356 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_352 fxok_BN_355

@[expose] def ft_BN_357 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_357 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_357 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_357 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_357 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_358 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_356 ft_BN_357

theorem fok_BN_358 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_358 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_356 fok_BN_357

theorem fxok_BN_358 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_358 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_356 fxok_BN_357

@[expose] def ft_BN_359 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)))

theorem fok_BN_359 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_359 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_359 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_359 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_360 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 161, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)))

theorem fok_BN_360 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_360 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_360 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_360 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_361 : FiniteInitTree4 := .split 2 ⟨false, 69, 640⟩ ft_BN_359 ft_BN_360

theorem fok_BN_361 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_361 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_359 fok_BN_360

theorem fxok_BN_361 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_361 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 69, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 640⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_359 fxok_BN_360

@[expose] def ft_BN_362 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_362 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_362 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_362 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_362 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_363 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_361 ft_BN_362

theorem fok_BN_363 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_363 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_361 fok_BN_362

theorem fxok_BN_363 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_363 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_361 fxok_BN_362

@[expose] def ft_BN_364 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_358 ft_BN_363

theorem fok_BN_364 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_364 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_358 fok_BN_363

theorem fxok_BN_364 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_364 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_358 fxok_BN_363

@[expose] def ft_BN_365 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_351 ft_BN_364

theorem fok_BN_365 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_365 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_351 fok_BN_364

theorem fxok_BN_365 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_365 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_351 fxok_BN_364

@[expose] def ft_BN_366 : FiniteInitTree4 := .split 2 ⟨false, 23, 320⟩ ft_BN_348 ft_BN_365

theorem fok_BN_366 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_366 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_348 fok_BN_365

theorem fxok_BN_366 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_366 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 320⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_348 fxok_BN_365

@[expose] def ft_BN_367 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ ft_BN_347 ft_BN_366

theorem fok_BN_367 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_367 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_347 fok_BN_366

theorem fxok_BN_367 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_367 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_347 fxok_BN_366

end BerryEsseen.Data.Finite12To14.Floor12

end

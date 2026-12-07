module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 3423. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_3419 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk) .leafOk)

theorem fok_BN_3419 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3419 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3419 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3419 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3420 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty (.split 2 ⟨false, 115, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk) .leafOk)))) (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk))

theorem fok_BN_3420 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3420 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3420 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3420 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3421 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3419 ft_BN_3420

theorem fok_BN_3421 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3421 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3419 fok_BN_3420

theorem fxok_BN_3421 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3421 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3419 fxok_BN_3420

@[expose] def ft_BN_3422 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3422 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3422 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3422 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3422 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3423 : FiniteInitTree4 := .split 2 ⟨false, 299, 640⟩ ft_BN_3421 ft_BN_3422

theorem fok_BN_3423 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3423 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3421 fok_BN_3422

theorem fxok_BN_3423 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3423 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 299, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3421 fxok_BN_3422

end BerryEsseen.Data.Finite12To14.Floor12

end

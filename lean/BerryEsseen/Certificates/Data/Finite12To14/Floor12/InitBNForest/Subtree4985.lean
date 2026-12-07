module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4985. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4959 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 3200000⟩ (.split 2 ⟨false, 713, 1280⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 1502173, 3200000⟩ .leafEmpty (.split 1 ⟨false, 8909409, 32000000⟩ (.split 2 ⟨false, 1449, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))) .leafEmpty)

theorem fok_BN_4959 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4959 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4959 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4959 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4960 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7576083, 16000000⟩ .leafEmpty (.split 1 ⟨false, 8909409, 32000000⟩ (.split 2 ⟨false, 1403, 2560⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty (.split 0 ⟨false, 727, 640⟩ .leafOk .leafOk)) .leafEmpty)))) .leafEmpty)))

theorem fok_BN_4960 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4960 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4960 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4960 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4961 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4961 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4961 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4961 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4961 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4962 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_4962 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4962 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4962 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4962 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4963 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty .leafOk))))

theorem fok_BN_4963 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4963 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4963 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4963 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4964 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4962 ft_BN_4963

theorem fok_BN_4964 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4964 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4962 fok_BN_4963

theorem fxok_BN_4964 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4964 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4962 fxok_BN_4963

@[expose] def ft_BN_4965 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4965 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4965 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4965 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4965 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4966 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_4964 ft_BN_4965

theorem fok_BN_4966 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4966 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4964 fok_BN_4965

theorem fxok_BN_4966 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4966 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4964 fxok_BN_4965

@[expose] def ft_BN_4967 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4961 ft_BN_4966

theorem fok_BN_4967 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4967 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4961 fok_BN_4966

theorem fxok_BN_4967 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4967 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4961 fxok_BN_4966

@[expose] def ft_BN_4968 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_4968 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4968 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4968 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4968 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4969 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4969 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4969 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4969 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4969 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4970 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4968 ft_BN_4969

theorem fok_BN_4970 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4970 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4968 fok_BN_4969

theorem fxok_BN_4970 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4970 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4968 fxok_BN_4969

@[expose] def ft_BN_4971 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4971 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4971 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4971 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4971 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4972 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_4970 ft_BN_4971

theorem fok_BN_4972 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4972 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4970 fok_BN_4971

theorem fxok_BN_4972 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_4972 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4970 fxok_BN_4971

@[expose] def ft_BN_4973 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_4973 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4973 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4973 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4973 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4974 : FiniteInitTree4 :=
  (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty .leafOk)))

theorem fok_BN_4974 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4974 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4974 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4974 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4975 : FiniteInitTree4 :=
  (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 727, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4975 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4975 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4975 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4975 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4976 : FiniteInitTree4 := .split 0 ⟨false, 363, 320⟩ ft_BN_4974 ft_BN_4975

theorem fok_BN_4976 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4976 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4974 fok_BN_4975

theorem fxok_BN_4976 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4976 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨363, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨363, 320⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4974 fxok_BN_4975

@[expose] def ft_BN_4977 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4973 ft_BN_4976

theorem fok_BN_4977 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4977 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4973 fok_BN_4976

theorem fxok_BN_4977 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4977 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4973 fxok_BN_4976

@[expose] def ft_BN_4978 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4978 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4978 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4978 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4978 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4979 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_4977 ft_BN_4978

theorem fok_BN_4979 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4979 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4977 fok_BN_4978

theorem fxok_BN_4979 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4979 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4977 fxok_BN_4978

@[expose] def ft_BN_4980 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_4972 ft_BN_4979

theorem fok_BN_4980 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4980 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4972 fok_BN_4979

theorem fxok_BN_4980 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4980 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4972 fxok_BN_4979

@[expose] def ft_BN_4981 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_4967 ft_BN_4980

theorem fok_BN_4981 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4981 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4967 fok_BN_4980

theorem fxok_BN_4981 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4981 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4967 fxok_BN_4980

@[expose] def ft_BN_4982 : FiniteInitTree4 := .split 2 ⟨false, 713, 1280⟩ ft_BN_4960 ft_BN_4981

theorem fok_BN_4982 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4982 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4960 fok_BN_4981

theorem fxok_BN_4982 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4982 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4960 fxok_BN_4981

@[expose] def ft_BN_4983 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4983 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4983 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4983 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4983 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4984 : FiniteInitTree4 := .split 1 ⟨false, 921663, 3200000⟩ ft_BN_4982 ft_BN_4983

theorem fok_BN_4984 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4984 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4982 fok_BN_4983

theorem fxok_BN_4984 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4984 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4982 fxok_BN_4983

@[expose] def ft_BN_4985 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_4959 ft_BN_4984

theorem fok_BN_4985 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4985 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4959 fok_BN_4984

theorem fxok_BN_4985 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_4985 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4959 fxok_BN_4984

end BerryEsseen.Data.Finite12To14.Floor12

end

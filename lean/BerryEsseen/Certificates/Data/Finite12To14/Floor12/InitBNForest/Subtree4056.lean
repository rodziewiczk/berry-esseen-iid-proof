module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4056. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_3948 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1219, 2560⟩ .leafEmpty (.split 0 ⟨false, 361, 320⟩ .leafOk .leafOk)))

theorem fok_BN_3948 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3948 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3948 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3948 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3949 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3949 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3949 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3949 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3949 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3950 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_3948 ft_BN_3949

theorem fok_BN_3950 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3950 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3948 fok_BN_3949

theorem fxok_BN_3950 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3950 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3948 fxok_BN_3949

@[expose] def ft_BN_3951 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk)))

theorem fok_BN_3951 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3951 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3951 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3951 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3952 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk)))

theorem fok_BN_3952 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3952 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3952 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3952 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3953 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_3951 ft_BN_3952

theorem fok_BN_3953 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3953 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3951 fok_BN_3952

theorem fxok_BN_3953 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3953 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3951 fxok_BN_3952

@[expose] def ft_BN_3954 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_3950 ft_BN_3953

theorem fok_BN_3954 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3954 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3950 fok_BN_3953

theorem fxok_BN_3954 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3954 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3950 fxok_BN_3953

@[expose] def ft_BN_3955 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk))) (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk))))

theorem fok_BN_3955 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3955 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3955 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3955 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3956 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3954 ft_BN_3955

theorem fok_BN_3956 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3956 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3954 fok_BN_3955

theorem fxok_BN_3956 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3956 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3954 fxok_BN_3955

@[expose] def ft_BN_3957 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3957 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3957 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3957 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3957 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3958 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 253, 512⟩ .leafEmpty (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_3958 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3958 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3958 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3958 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3959 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 253, 512⟩ .leafEmpty (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_3959 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3959 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3959 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3959 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3960 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3960 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3960 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3960 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3960 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3961 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3961 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3961 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3961 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3961 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3962 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3960 ft_BN_3961

theorem fok_BN_3962 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3962 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3960 fok_BN_3961

theorem fxok_BN_3962 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3962 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3960 fxok_BN_3961

@[expose] def ft_BN_3963 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3963 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3963 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3963 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3963 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3964 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_3962 ft_BN_3963

theorem fok_BN_3964 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3964 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3962 fok_BN_3963

theorem fxok_BN_3964 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3964 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3962 fxok_BN_3963

@[expose] def ft_BN_3965 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_3959 ft_BN_3964

theorem fok_BN_3965 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3965 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3959 fok_BN_3964

theorem fxok_BN_3965 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3965 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3959 fxok_BN_3964

@[expose] def ft_BN_3966 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_3958 ft_BN_3965

theorem fok_BN_3966 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3966 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3958 fok_BN_3965

theorem fxok_BN_3966 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3966 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3958 fxok_BN_3965

@[expose] def ft_BN_3967 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3957 ft_BN_3966

theorem fok_BN_3967 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3967 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3957 fok_BN_3966

theorem fxok_BN_3967 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3967 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3957 fxok_BN_3966

@[expose] def ft_BN_3968 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_3956 ft_BN_3967

theorem fok_BN_3968 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3968 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3956 fok_BN_3967

theorem fxok_BN_3968 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_3968 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3956 fxok_BN_3967

@[expose] def ft_BN_3969 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_3969 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3969 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3969 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3969 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3970 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3970 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3970 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3970 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3970 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3971 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) .leafOk)

theorem fok_BN_3971 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3971 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3971 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3971 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3972 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_3970 ft_BN_3971

theorem fok_BN_3972 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3972 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3970 fok_BN_3971

theorem fxok_BN_3972 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3972 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3970 fxok_BN_3971

@[expose] def ft_BN_3973 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3969 ft_BN_3972

theorem fok_BN_3973 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3973 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3969 fok_BN_3972

theorem fxok_BN_3973 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3973 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3969 fxok_BN_3972

@[expose] def ft_BN_3974 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_3974 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3974 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3974 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3974 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3975 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_3973 ft_BN_3974

theorem fok_BN_3975 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3975 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3973 fok_BN_3974

theorem fxok_BN_3975 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3975 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3973 fxok_BN_3974

@[expose] def ft_BN_3976 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 363, 320⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_3976 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3976 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3976 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3976 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3977 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_3975 ft_BN_3976

theorem fok_BN_3977 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3977 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3975 fok_BN_3976

theorem fxok_BN_3977 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3977 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3975 fxok_BN_3976

@[expose] def ft_BN_3978 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3978 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3978 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3978 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3978 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3979 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3977 ft_BN_3978

theorem fok_BN_3979 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3979 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3977 fok_BN_3978

theorem fxok_BN_3979 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3979 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3977 fxok_BN_3978

@[expose] def ft_BN_3980 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3980 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3980 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3980 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3980 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3981 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ .leafEmpty (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_3981 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3981 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3981 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3981 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3982 : FiniteInitTree4 :=
  (.split 0 ⟨false, 361, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3982 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3982 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3982 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3982 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3983 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3981 ft_BN_3982

theorem fok_BN_3983 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3983 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3981 fok_BN_3982

theorem fxok_BN_3983 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3983 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3981 fxok_BN_3982

@[expose] def ft_BN_3984 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3984 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3984 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3984 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3984 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3985 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_3983 ft_BN_3984

theorem fok_BN_3985 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3985 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3983 fok_BN_3984

theorem fxok_BN_3985 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3985 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3983 fxok_BN_3984

@[expose] def ft_BN_3986 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_3986 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3986 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3986 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3986 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3987 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_3985 ft_BN_3986

theorem fok_BN_3987 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3987 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3985 fok_BN_3986

theorem fxok_BN_3987 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3987 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3985 fxok_BN_3986

@[expose] def ft_BN_3988 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_3988 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3988 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3988 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3988 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3989 : FiniteInitTree4 :=
  (.split 0 ⟨false, 363, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_3989 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3989 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3989 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3989 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3990 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3988 ft_BN_3989

theorem fok_BN_3990 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3990 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3988 fok_BN_3989

theorem fxok_BN_3990 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3990 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3988 fxok_BN_3989

@[expose] def ft_BN_3991 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3991 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3991 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3991 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3991 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3992 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_3990 ft_BN_3991

theorem fok_BN_3992 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3992 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3990 fok_BN_3991

theorem fxok_BN_3992 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_3992 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3990 fxok_BN_3991

@[expose] def ft_BN_3993 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_3993 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3993 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3993 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3993 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3994 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_3992 ft_BN_3993

theorem fok_BN_3994 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3994 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3992 fok_BN_3993

theorem fxok_BN_3994 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3994 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3992 fxok_BN_3993

@[expose] def ft_BN_3995 : FiniteInitTree4 := .split 0 ⟨false, 181, 160⟩ ft_BN_3987 ft_BN_3994

theorem fok_BN_3995 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3995 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3987 fok_BN_3994

theorem fxok_BN_3995 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3995 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨181, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨181, 160⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3987 fxok_BN_3994

@[expose] def ft_BN_3996 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3980 ft_BN_3995

theorem fok_BN_3996 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3996 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3980 fok_BN_3995

theorem fxok_BN_3996 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3996 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3980 fxok_BN_3995

@[expose] def ft_BN_3997 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_3979 ft_BN_3996

theorem fok_BN_3997 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3997 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3979 fok_BN_3996

theorem fxok_BN_3997 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3997 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3979 fxok_BN_3996

@[expose] def ft_BN_3998 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_3968 ft_BN_3997

theorem fok_BN_3998 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3998 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3968 fok_BN_3997

theorem fxok_BN_3998 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_3998 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3968 fxok_BN_3997

@[expose] def ft_BN_3999 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)))

theorem fok_BN_3999 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3999 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3999 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_3999 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4000 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)))

theorem fok_BN_4000 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4000 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4000 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4000 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4001 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_3999 ft_BN_4000

theorem fok_BN_4001 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4001 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3999 fok_BN_4000

theorem fxok_BN_4001 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4001 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3999 fxok_BN_4000

@[expose] def ft_BN_4002 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_4002 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4002 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4002 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4002 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4003 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) .leafOk) .leafOk))

theorem fok_BN_4003 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4003 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4003 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4003 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4004 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4002 ft_BN_4003

theorem fok_BN_4004 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4004 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4002 fok_BN_4003

theorem fxok_BN_4004 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4004 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4002 fxok_BN_4003

@[expose] def ft_BN_4005 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4001 ft_BN_4004

theorem fok_BN_4005 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4005 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4001 fok_BN_4004

theorem fxok_BN_4005 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4005 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4001 fxok_BN_4004

@[expose] def ft_BN_4006 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)))

theorem fok_BN_4006 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4006 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4006 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4006 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4007 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)))

theorem fok_BN_4007 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4007 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4007 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4007 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4008 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4006 ft_BN_4007

theorem fok_BN_4008 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4008 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4006 fok_BN_4007

theorem fxok_BN_4008 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4008 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4006 fxok_BN_4007

@[expose] def ft_BN_4009 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_4005 ft_BN_4008

theorem fok_BN_4009 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4009 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4005 fok_BN_4008

theorem fxok_BN_4009 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4009 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4005 fxok_BN_4008

@[expose] def ft_BN_4010 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_4010 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4010 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4010 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4010 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4011 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4011 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4011 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4011 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4011 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4012 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1219, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty))) .leafEmpty)

theorem fok_BN_4012 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4012 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4012 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4012 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4013 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4011 ft_BN_4012

theorem fok_BN_4013 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4013 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4011 fok_BN_4012

theorem fxok_BN_4013 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4013 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4011 fxok_BN_4012

@[expose] def ft_BN_4014 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4010 ft_BN_4013

theorem fok_BN_4014 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4014 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4010 fok_BN_4013

theorem fxok_BN_4014 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4014 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4010 fxok_BN_4013

@[expose] def ft_BN_4015 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_4015 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4015 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4015 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4015 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4016 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4016 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4016 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4016 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4016 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4017 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4015 ft_BN_4016

theorem fok_BN_4017 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4017 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4015 fok_BN_4016

theorem fxok_BN_4017 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4017 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4015 fxok_BN_4016

@[expose] def ft_BN_4018 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4018 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4018 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4018 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4018 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4019 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_4019 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4019 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4019 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4019 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4020 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_4018 ft_BN_4019

theorem fok_BN_4020 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4020 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4018 fok_BN_4019

theorem fxok_BN_4020 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4020 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4018 fxok_BN_4019

@[expose] def ft_BN_4021 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4021 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4021 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4021 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4021 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4022 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4020 ft_BN_4021

theorem fok_BN_4022 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4022 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4020 fok_BN_4021

theorem fxok_BN_4022 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4022 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4020 fxok_BN_4021

@[expose] def ft_BN_4023 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4017 ft_BN_4022

theorem fok_BN_4023 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4023 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4017 fok_BN_4022

theorem fxok_BN_4023 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4023 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4017 fxok_BN_4022

@[expose] def ft_BN_4024 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4024 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4024 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4024 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4024 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4025 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafEmpty))))) .leafOk))

theorem fok_BN_4025 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4025 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4025 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4025 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4026 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_4024 ft_BN_4025

theorem fok_BN_4026 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4026 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4024 fok_BN_4025

theorem fxok_BN_4026 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4026 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4024 fxok_BN_4025

@[expose] def ft_BN_4027 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4027 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4027 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4027 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4027 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4028 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4026 ft_BN_4027

theorem fok_BN_4028 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4028 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4026 fok_BN_4027

theorem fxok_BN_4028 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4028 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4026 fxok_BN_4027

@[expose] def ft_BN_4029 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4029 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4029 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4029 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4029 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4030 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15315211, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_4030 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4030 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4030 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4030 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4031 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_4029 ft_BN_4030

theorem fok_BN_4031 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4031 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4029 fok_BN_4030

theorem fxok_BN_4031 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4031 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4029 fxok_BN_4030

@[expose] def ft_BN_4032 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4032 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4032 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4032 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4032 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4033 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4031 ft_BN_4032

theorem fok_BN_4033 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4033 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4031 fok_BN_4032

theorem fxok_BN_4033 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4033 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4031 fxok_BN_4032

@[expose] def ft_BN_4034 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4028 ft_BN_4033

theorem fok_BN_4034 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4034 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4028 fok_BN_4033

theorem fxok_BN_4034 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4034 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4028 fxok_BN_4033

@[expose] def ft_BN_4035 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4023 ft_BN_4034

theorem fok_BN_4035 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4035 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4023 fok_BN_4034

theorem fxok_BN_4035 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4035 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4023 fxok_BN_4034

@[expose] def ft_BN_4036 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_4014 ft_BN_4035

theorem fok_BN_4036 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4036 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4014 fok_BN_4035

theorem fxok_BN_4036 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4036 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4014 fxok_BN_4035

@[expose] def ft_BN_4037 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4009 ft_BN_4036

theorem fok_BN_4037 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4037 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4009 fok_BN_4036

theorem fxok_BN_4037 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4037 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4009 fxok_BN_4036

@[expose] def ft_BN_4038 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_4038 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4038 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4038 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4038 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4039 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafEmpty))

theorem fok_BN_4039 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4039 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4039 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4039 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4040 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4038 ft_BN_4039

theorem fok_BN_4040 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4040 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4038 fok_BN_4039

theorem fxok_BN_4040 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4040 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4038 fxok_BN_4039

@[expose] def ft_BN_4041 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk)))

theorem fok_BN_4041 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4041 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4041 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4041 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4042 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_4040 ft_BN_4041

theorem fok_BN_4042 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4042 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4040 fok_BN_4041

theorem fxok_BN_4042 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4042 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4040 fxok_BN_4041

@[expose] def ft_BN_4043 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)

theorem fok_BN_4043 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4043 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4043 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4043 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4044 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

theorem fok_BN_4044 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4044 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4044 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4044 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4045 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_4045 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4045 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4045 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4045 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4046 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_4044 ft_BN_4045

theorem fok_BN_4046 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4046 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4044 fok_BN_4045

theorem fxok_BN_4046 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4046 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4044 fxok_BN_4045

@[expose] def ft_BN_4047 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4047 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4047 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4047 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4047 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4048 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4046 ft_BN_4047

theorem fok_BN_4048 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4048 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4046 fok_BN_4047

theorem fxok_BN_4048 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4048 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4046 fxok_BN_4047

@[expose] def ft_BN_4049 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4049 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4049 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4049 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4049 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4050 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4048 ft_BN_4049

theorem fok_BN_4050 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4050 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4048 fok_BN_4049

theorem fxok_BN_4050 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4050 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4048 fxok_BN_4049

@[expose] def ft_BN_4051 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 253, 512⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)

theorem fok_BN_4051 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4051 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4051 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4051 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4052 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4050 ft_BN_4051

theorem fok_BN_4052 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4052 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4050 fok_BN_4051

theorem fxok_BN_4052 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4052 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4050 fxok_BN_4051

@[expose] def ft_BN_4053 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_4043 ft_BN_4052

theorem fok_BN_4053 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4053 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4043 fok_BN_4052

theorem fxok_BN_4053 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4053 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4043 fxok_BN_4052

@[expose] def ft_BN_4054 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4042 ft_BN_4053

theorem fok_BN_4054 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4054 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4042 fok_BN_4053

theorem fxok_BN_4054 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4054 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4042 fxok_BN_4053

@[expose] def ft_BN_4055 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_4037 ft_BN_4054

theorem fok_BN_4055 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4055 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4037 fok_BN_4054

theorem fxok_BN_4055 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4055 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4037 fxok_BN_4054

@[expose] def ft_BN_4056 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_3998 ft_BN_4055

theorem fok_BN_4056 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4056 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3998 fok_BN_4055

theorem fxok_BN_4056 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4056 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3998 fxok_BN_4055

end BerryEsseen.Data.Finite12To14.Floor12

end

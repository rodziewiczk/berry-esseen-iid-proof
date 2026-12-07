module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7196. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7170 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty (.split 2 ⟨false, 759, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 363, 320⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty)) (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_7170 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7170 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7170 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7170 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7171 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty (.split 2 ⟨false, 759, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty))

theorem fok_BN_7171 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7171 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7171 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7171 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7172 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_7170 ft_BN_7171

theorem fok_BN_7172 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7172 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7170 fok_BN_7171

theorem fxok_BN_7172 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7172 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7170 fxok_BN_7171

@[expose] def ft_BN_7173 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7173 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7173 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7173 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7173 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7174 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ .leafOk .leafOk)) .leafOk)) .leafOk)) (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 299, 512⟩ .leafOk .leafOk)))

theorem fok_BN_7174 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7174 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7174 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7174 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7175 : FiniteInitTree4 :=
  (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_7175 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7175 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7175 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7175 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7176 : FiniteInitTree4 :=
  (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk) .leafOk) .leafOk)) .leafOk)) .leafOk)

theorem fok_BN_7176 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7176 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7176 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7176 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7177 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_7175 ft_BN_7176

theorem fok_BN_7177 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7177 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7175 fok_BN_7176

theorem fxok_BN_7177 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7177 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7175 fxok_BN_7176

@[expose] def ft_BN_7178 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 299, 512⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 15315211, 32000000⟩ .leafOk (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))))

theorem fok_BN_7178 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7178 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7178 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7178 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7179 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7177 ft_BN_7178

theorem fok_BN_7179 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7179 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7177 fok_BN_7178

theorem fxok_BN_7179 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7179 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7177 fxok_BN_7178

@[expose] def ft_BN_7180 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_7174 ft_BN_7179

theorem fok_BN_7180 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7180 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7174 fok_BN_7179

theorem fxok_BN_7180 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7180 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7174 fxok_BN_7179

@[expose] def ft_BN_7181 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7181 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7181 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7181 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7181 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7182 : FiniteInitTree4 := .split 2 ⟨false, 759, 1280⟩ ft_BN_7180 ft_BN_7181

theorem fok_BN_7182 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7182 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7180 fok_BN_7181

theorem fxok_BN_7182 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7182 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7180 fxok_BN_7181

@[expose] def ft_BN_7183 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_7173 ft_BN_7182

theorem fok_BN_7183 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7183 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7173 fok_BN_7182

theorem fxok_BN_7183 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7183 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7173 fxok_BN_7182

@[expose] def ft_BN_7184 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7184 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7184 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7184 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7184 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7185 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty (.split 2 ⟨false, 299, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 8294967, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_7185 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7185 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7185 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7185 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7186 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ .leafOk (.split 2 ⟨false, 299, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_7186 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7186 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7186 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_7186 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7187 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 299, 512⟩ .leafOk .leafEmpty) .leafOk)

theorem fok_BN_7187 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7187 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7187 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7187 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7188 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_7186 ft_BN_7187

theorem fok_BN_7188 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7188 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7186 fok_BN_7187

theorem fxok_BN_7188 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7188 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7186 fxok_BN_7187

@[expose] def ft_BN_7189 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_7185 ft_BN_7188

theorem fok_BN_7189 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7189 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7185 fok_BN_7188

theorem fxok_BN_7189 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7189 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7185 fxok_BN_7188

@[expose] def ft_BN_7190 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 8294967, 32000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_7190 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7190 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7190 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7190 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7191 : FiniteInitTree4 := .split 2 ⟨false, 759, 1280⟩ ft_BN_7189 ft_BN_7190

theorem fok_BN_7191 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7191 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7189 fok_BN_7190

theorem fxok_BN_7191 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7191 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7189 fxok_BN_7190

@[expose] def ft_BN_7192 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_7184 ft_BN_7191

theorem fok_BN_7192 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7192 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7184 fok_BN_7191

theorem fxok_BN_7192 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7192 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7184 fxok_BN_7191

@[expose] def ft_BN_7193 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_7183 ft_BN_7192

theorem fok_BN_7193 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7193 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7183 fok_BN_7192

theorem fxok_BN_7193 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7193 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7183 fxok_BN_7192

@[expose] def ft_BN_7194 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_7172 ft_BN_7193

theorem fok_BN_7194 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7194 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7172 fok_BN_7193

theorem fxok_BN_7194 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7194 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7172 fxok_BN_7193

@[expose] def ft_BN_7195 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7195 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7195 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7195 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7195 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7196 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ ft_BN_7194 ft_BN_7195

theorem fok_BN_7196 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7196 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7194 fok_BN_7195

theorem fxok_BN_7196 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_7196 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7194 fxok_BN_7195

end BerryEsseen.Data.Finite12To14.Floor12

end

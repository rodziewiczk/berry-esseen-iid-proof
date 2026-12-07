module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7915. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7837 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_7837 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7837 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7837 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7837 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7838 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_7838 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7838 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7838 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7838 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7839 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7837 ft_BN_7838

theorem fok_BN_7839 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7839 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7837 fok_BN_7838

theorem fxok_BN_7839 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7839 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7837 fxok_BN_7838

@[expose] def ft_BN_7840 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7840 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7840 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7840 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7840 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7841 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7839 ft_BN_7840

theorem fok_BN_7841 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7841 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7839 fok_BN_7840

theorem fxok_BN_7841 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7841 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7839 fxok_BN_7840

@[expose] def ft_BN_7842 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_7842 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7842 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7842 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7842 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7843 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty (.split 0 ⟨false, 293, 256⟩ .leafOk .leafOk))))

theorem fok_BN_7843 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7843 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7843 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7843 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7844 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1467, 1280⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk)))

theorem fok_BN_7844 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7844 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7844 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7844 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7845 : FiniteInitTree4 := .split 0 ⟨false, 733, 640⟩ ft_BN_7843 ft_BN_7844

theorem fok_BN_7845 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7845 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7843 fok_BN_7844

theorem fxok_BN_7845 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7845 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7843 fxok_BN_7844

@[expose] def ft_BN_7846 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7842 ft_BN_7845

theorem fok_BN_7846 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7846 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7842 fok_BN_7845

theorem fxok_BN_7846 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7846 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7842 fxok_BN_7845

@[expose] def ft_BN_7847 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7847 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7847 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7847 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7847 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7848 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7846 ft_BN_7847

theorem fok_BN_7848 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7848 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7846 fok_BN_7847

theorem fxok_BN_7848 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7848 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7846 fxok_BN_7847

@[expose] def ft_BN_7849 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7841 ft_BN_7848

theorem fok_BN_7849 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7849 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7841 fok_BN_7848

theorem fxok_BN_7849 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7849 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7841 fxok_BN_7848

@[expose] def ft_BN_7850 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_7850 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7850 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7850 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7850 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7851 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) (.split 2 ⟨false, 1219, 2048⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 60967363, 128000000⟩ .leafEmpty (.split 1 ⟨false, 74654703, 256000000⟩ .leafEmpty .leafEmpty))))))

theorem fok_BN_7851 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7851 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7851 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7851 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7852 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7850 ft_BN_7851

theorem fok_BN_7852 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7852 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7850 fok_BN_7851

theorem fxok_BN_7852 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7852 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7850 fxok_BN_7851

@[expose] def ft_BN_7853 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1469, 1280⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7853 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7853 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7853 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7853 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7854 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafOk) .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7854 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7854 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7854 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7854 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7855 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7853 ft_BN_7854

theorem fok_BN_7855 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7855 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7853 fok_BN_7854

theorem fxok_BN_7855 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7855 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7853 fxok_BN_7854

@[expose] def ft_BN_7856 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7852 ft_BN_7855

theorem fok_BN_7856 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7856 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7852 fok_BN_7855

theorem fxok_BN_7856 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7856 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7852 fxok_BN_7855

@[expose] def ft_BN_7857 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7857 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7857 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7857 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7857 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7858 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7856 ft_BN_7857

theorem fok_BN_7858 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7858 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7856 fok_BN_7857

theorem fxok_BN_7858 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7858 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7856 fxok_BN_7857

@[expose] def ft_BN_7859 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_7859 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7859 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7859 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7859 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7860 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1469, 1280⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7860 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7860 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7860 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7860 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7861 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7859 ft_BN_7860

theorem fok_BN_7861 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7861 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7859 fok_BN_7860

theorem fxok_BN_7861 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7861 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7859 fxok_BN_7860

@[expose] def ft_BN_7862 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7862 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7862 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7862 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7862 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7863 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7861 ft_BN_7862

theorem fok_BN_7863 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7863 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7861 fok_BN_7862

theorem fxok_BN_7863 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7863 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7861 fxok_BN_7862

@[expose] def ft_BN_7864 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7858 ft_BN_7863

theorem fok_BN_7864 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7864 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7858 fok_BN_7863

theorem fxok_BN_7864 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7864 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7858 fxok_BN_7863

@[expose] def ft_BN_7865 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7849 ft_BN_7864

theorem fok_BN_7865 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7865 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7849 fok_BN_7864

theorem fxok_BN_7865 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7865 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7849 fxok_BN_7864

@[expose] def ft_BN_7866 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk))

theorem fok_BN_7866 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7866 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7866 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7866 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7867 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7867 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7867 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7867 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7867 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7868 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_7868 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7868 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7868 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7868 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7869 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7867 ft_BN_7868

theorem fok_BN_7869 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7869 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7867 fok_BN_7868

theorem fxok_BN_7869 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7869 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7867 fxok_BN_7868

@[expose] def ft_BN_7870 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7866 ft_BN_7869

theorem fok_BN_7870 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7870 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7866 fok_BN_7869

theorem fxok_BN_7870 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7870 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7866 fxok_BN_7869

@[expose] def ft_BN_7871 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7871 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7871 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7871 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7871 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7872 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk)

theorem fok_BN_7872 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7872 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7872 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7872 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7873 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7871 ft_BN_7872

theorem fok_BN_7873 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7873 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7871 fok_BN_7872

theorem fxok_BN_7873 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7873 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7871 fxok_BN_7872

@[expose] def ft_BN_7874 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_7874 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7874 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7874 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7874 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7875 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1467, 1280⟩ (.split 3 ⟨false, 61032581, 128000000⟩ .leafEmpty (.split 1 ⟨false, 15053829, 51200000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 61032581, 128000000⟩ .leafOk (.split 1 ⟨false, 15053829, 51200000⟩ .leafEmpty .leafEmpty)))) .leafEmpty) .leafEmpty)

theorem fok_BN_7875 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7875 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7875 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7875 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7876 : FiniteInitTree4 := .split 0 ⟨false, 733, 640⟩ ft_BN_7874 ft_BN_7875

theorem fok_BN_7876 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7876 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7874 fok_BN_7875

theorem fxok_BN_7876 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7876 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7874 fxok_BN_7875

@[expose] def ft_BN_7877 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 293, 256⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 293, 256⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_7877 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7877 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7877 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7877 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7878 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 1467, 1280⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 1467, 1280⟩ .leafOk .leafEmpty) .leafOk) .leafEmpty))

theorem fok_BN_7878 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7878 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7878 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7878 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7879 : FiniteInitTree4 := .split 0 ⟨false, 733, 640⟩ ft_BN_7877 ft_BN_7878

theorem fok_BN_7879 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7879 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7877 fok_BN_7878

theorem fxok_BN_7879 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7879 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨733, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨733, 640⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7877 fxok_BN_7878

@[expose] def ft_BN_7880 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7876 ft_BN_7879

theorem fok_BN_7880 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7880 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7876 fok_BN_7879

theorem fxok_BN_7880 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7880 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7876 fxok_BN_7879

@[expose] def ft_BN_7881 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7873 ft_BN_7880

theorem fok_BN_7881 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7881 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7873 fok_BN_7880

theorem fxok_BN_7881 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7881 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7873 fxok_BN_7880

@[expose] def ft_BN_7882 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7870 ft_BN_7881

theorem fok_BN_7882 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7882 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7870 fok_BN_7881

theorem fxok_BN_7882 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7882 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7870 fxok_BN_7881

@[expose] def ft_BN_7883 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7883 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7883 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7883 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7883 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7884 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_7884 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7884 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7884 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7884 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7885 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7883 ft_BN_7884

theorem fok_BN_7885 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7885 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7883 fok_BN_7884

theorem fxok_BN_7885 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7885 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7883 fxok_BN_7884

@[expose] def ft_BN_7886 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1469, 1280⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_7886 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7886 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7886 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7886 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7887 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_7887 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7887 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7887 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7887 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7888 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7886 ft_BN_7887

theorem fok_BN_7888 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7888 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7886 fok_BN_7887

theorem fxok_BN_7888 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7888 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7886 fxok_BN_7887

@[expose] def ft_BN_7889 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_7889 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7889 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7889 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7889 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7890 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) (.split 2 ⟨false, 6233, 10240⟩ .leafEmpty .leafOk)))

theorem fok_BN_7890 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7890 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7890 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7890 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7891 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7889 ft_BN_7890

theorem fok_BN_7891 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7891 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7889 fok_BN_7890

theorem fxok_BN_7891 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7891 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7889 fxok_BN_7890

@[expose] def ft_BN_7892 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7888 ft_BN_7891

theorem fok_BN_7892 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7892 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7888 fok_BN_7891

theorem fxok_BN_7892 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7892 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7888 fxok_BN_7891

@[expose] def ft_BN_7893 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7885 ft_BN_7892

theorem fok_BN_7893 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7893 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7885 fok_BN_7892

theorem fxok_BN_7893 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7893 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7885 fxok_BN_7892

@[expose] def ft_BN_7894 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))

theorem fok_BN_7894 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7894 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7894 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7894 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7895 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1469, 1280⟩ (.split 3 ⟨false, 61032581, 128000000⟩ .leafOk .leafEmpty) .leafOk)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty))

theorem fok_BN_7895 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7895 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7895 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7895 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7896 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_7896 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7896 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7896 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7896 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7897 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7895 ft_BN_7896

theorem fok_BN_7897 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7897 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7895 fok_BN_7896

theorem fxok_BN_7897 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7897 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7895 fxok_BN_7896

@[expose] def ft_BN_7898 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7894 ft_BN_7897

theorem fok_BN_7898 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7898 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7894 fok_BN_7897

theorem fxok_BN_7898 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7898 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7894 fxok_BN_7897

@[expose] def ft_BN_7899 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7893 ft_BN_7898

theorem fok_BN_7899 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7899 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7893 fok_BN_7898

theorem fxok_BN_7899 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7899 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7893 fxok_BN_7898

@[expose] def ft_BN_7900 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7882 ft_BN_7899

theorem fok_BN_7900 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7900 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7882 fok_BN_7899

theorem fxok_BN_7900 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7900 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7882 fxok_BN_7899

@[expose] def ft_BN_7901 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7865 ft_BN_7900

theorem fok_BN_7901 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7901 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7865 fok_BN_7900

theorem fxok_BN_7901 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7901 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7865 fxok_BN_7900

@[expose] def ft_BN_7902 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7902 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7902 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7902 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7902 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7903 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_7901 ft_BN_7902

theorem fok_BN_7903 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7903 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7901 fok_BN_7902

theorem fxok_BN_7903 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7903 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7901 fxok_BN_7902

@[expose] def ft_BN_7904 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)

theorem fok_BN_7904 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7904 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7904 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7904 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7905 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)

theorem fok_BN_7905 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7905 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7905 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7905 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7906 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7904 ft_BN_7905

theorem fok_BN_7906 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7906 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7904 fok_BN_7905

theorem fxok_BN_7906 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7906 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7904 fxok_BN_7905

@[expose] def ft_BN_7907 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty))) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_7907 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7907 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7907 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7907 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7908 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ .leafEmpty (.split 0 ⟨false, 733, 640⟩ .leafOk .leafEmpty)) .leafEmpty)

theorem fok_BN_7908 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7908 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7908 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7908 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7909 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7907 ft_BN_7908

theorem fok_BN_7909 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7909 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7907 fok_BN_7908

theorem fxok_BN_7909 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7909 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7907 fxok_BN_7908

@[expose] def ft_BN_7910 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_7910 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7910 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7910 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7910 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7911 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7909 ft_BN_7910

theorem fok_BN_7911 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7911 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7909 fok_BN_7910

theorem fxok_BN_7911 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7911 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7909 fxok_BN_7910

@[expose] def ft_BN_7912 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7906 ft_BN_7911

theorem fok_BN_7912 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7912 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7906 fok_BN_7911

theorem fxok_BN_7912 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7912 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7906 fxok_BN_7911

@[expose] def ft_BN_7913 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7913 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7913 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7913 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7913 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7914 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_7912 ft_BN_7913

theorem fok_BN_7914 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7914 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7912 fok_BN_7913

theorem fxok_BN_7914 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7914 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7912 fxok_BN_7913

@[expose] def ft_BN_7915 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7903 ft_BN_7914

theorem fok_BN_7915 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7915 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7903 fok_BN_7914

theorem fxok_BN_7915 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7915 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7903 fxok_BN_7914

end BerryEsseen.Data.Finite12To14.Floor12

end

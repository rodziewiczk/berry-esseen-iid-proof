module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 8104. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_8018 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8018 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8018 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8018 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8018 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8019 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)))))

theorem fok_BN_8019 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8019 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8019 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8019 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8020 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8018 ft_BN_8019

theorem fok_BN_8020 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8020 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8018 fok_BN_8019

theorem fxok_BN_8020 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8020 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8018 fxok_BN_8019

@[expose] def ft_BN_8021 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8021 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8021 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8021 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8021 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8022 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6279, 10240⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_8022 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8022 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8022 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8022 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8023 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_8023 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8023 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8023 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8023 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8024 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_8022 ft_BN_8023

theorem fok_BN_8024 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8024 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8022 fok_BN_8023

theorem fxok_BN_8024 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8024 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8022 fxok_BN_8023

@[expose] def ft_BN_8025 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8021 ft_BN_8024

theorem fok_BN_8025 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8025 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8021 fok_BN_8024

theorem fxok_BN_8025 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8025 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8021 fxok_BN_8024

@[expose] def ft_BN_8026 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8020 ft_BN_8025

theorem fok_BN_8026 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8026 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8020 fok_BN_8025

theorem fxok_BN_8026 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8026 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8020 fxok_BN_8025

@[expose] def ft_BN_8027 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8027 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8027 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8027 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8027 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8028 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_8028 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8028 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8028 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8028 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8029 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_8029 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8029 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8029 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8029 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8030 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_8028 ft_BN_8029

theorem fok_BN_8030 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8030 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8028 fok_BN_8029

theorem fxok_BN_8030 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8030 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8028 fxok_BN_8029

@[expose] def ft_BN_8031 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8027 ft_BN_8030

theorem fok_BN_8031 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8031 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8027 fok_BN_8030

theorem fxok_BN_8031 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8031 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8027 fxok_BN_8030

@[expose] def ft_BN_8032 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8032 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8032 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8032 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8032 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8033 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6279, 10240⟩ .leafEmpty (.split 0 ⟨false, 1461, 1280⟩ .leafEmpty .leafOk))))

theorem fok_BN_8033 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8033 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8033 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8033 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8034 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6279, 10240⟩ .leafEmpty (.split 0 ⟨false, 1463, 1280⟩ .leafOk .leafOk))) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6279, 10240⟩ .leafEmpty (.split 0 ⟨false, 1463, 1280⟩ .leafOk .leafOk))))

theorem fok_BN_8034 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8034 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8034 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8034 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8035 : FiniteInitTree4 := .split 0 ⟨false, 731, 640⟩ ft_BN_8033 ft_BN_8034

theorem fok_BN_8035 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8035 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8033 fok_BN_8034

theorem fxok_BN_8035 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8035 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8033 fxok_BN_8034

@[expose] def ft_BN_8036 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_8036 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8036 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8036 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8036 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8037 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_8035 ft_BN_8036

theorem fok_BN_8037 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8037 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8035 fok_BN_8036

theorem fxok_BN_8037 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8037 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8035 fxok_BN_8036

@[expose] def ft_BN_8038 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8032 ft_BN_8037

theorem fok_BN_8038 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8038 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8032 fok_BN_8037

theorem fxok_BN_8038 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8038 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8032 fxok_BN_8037

@[expose] def ft_BN_8039 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8031 ft_BN_8038

theorem fok_BN_8039 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8039 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8031 fok_BN_8038

theorem fxok_BN_8039 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8039 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8031 fxok_BN_8038

@[expose] def ft_BN_8040 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_8026 ft_BN_8039

theorem fok_BN_8040 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8040 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8026 fok_BN_8039

theorem fxok_BN_8040 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8040 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8026 fxok_BN_8039

@[expose] def ft_BN_8041 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6371, 10240⟩ .leafOk (.split 0 ⟨false, 1459, 1280⟩ .leafEmpty .leafOk))))) .leafEmpty))

theorem fok_BN_8041 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8041 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8041 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8041 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8042 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8042 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8042 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8042 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8042 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8043 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6371, 10240⟩ (.split 0 ⟨false, 1457, 1280⟩ .leafOk .leafOk) (.split 0 ⟨false, 1457, 1280⟩ .leafEmpty (.split 3 ⟨false, 61097799, 128000000⟩ (.split 1 ⟨false, 75883587, 256000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 75883587, 256000000⟩ .leafEmpty .leafOk))))))

theorem fok_BN_8043 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨729, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8043 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8043 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨729, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8043 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8044 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6371, 10240⟩ .leafOk (.split 0 ⟨false, 1459, 1280⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_8044 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨729, 640⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8044 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8044 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨729, 640⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8044 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8045 : FiniteInitTree4 := .split 0 ⟨false, 729, 640⟩ ft_BN_8043 ft_BN_8044

theorem fok_BN_8045 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8045 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨729, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨729, 640⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8043 fok_BN_8044

theorem fxok_BN_8045 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8045 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨729, 640⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨729, 640⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8043 fxok_BN_8044

@[expose] def ft_BN_8046 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8046 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8046 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8046 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8046 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8047 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_8045 ft_BN_8046

theorem fok_BN_8047 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8047 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8045 fok_BN_8046

theorem fxok_BN_8047 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8047 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8045 fxok_BN_8046

@[expose] def ft_BN_8048 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8042 ft_BN_8047

theorem fok_BN_8048 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8048 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8042 fok_BN_8047

theorem fxok_BN_8048 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8048 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8042 fxok_BN_8047

@[expose] def ft_BN_8049 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8041 ft_BN_8048

theorem fok_BN_8049 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8049 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8041 fok_BN_8048

theorem fxok_BN_8049 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8049 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8041 fxok_BN_8048

@[expose] def ft_BN_8050 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6417, 10240⟩ .leafOk .leafEmpty))) .leafOk)))

theorem fok_BN_8050 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8050 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8050 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8050 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8051 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafOk (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6417, 10240⟩ .leafOk .leafEmpty)) .leafOk) .leafOk)))

theorem fok_BN_8051 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8051 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8051 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8051 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8052 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8050 ft_BN_8051

theorem fok_BN_8052 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8052 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8050 fok_BN_8051

theorem fxok_BN_8052 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8052 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8050 fxok_BN_8051

@[expose] def ft_BN_8053 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_8049 ft_BN_8052

theorem fok_BN_8053 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8053 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8049 fok_BN_8052

theorem fxok_BN_8053 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8053 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8049 fxok_BN_8052

@[expose] def ft_BN_8054 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_8040 ft_BN_8053

theorem fok_BN_8054 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8054 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8040 fok_BN_8053

theorem fxok_BN_8054 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8054 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8040 fxok_BN_8053

@[expose] def ft_BN_8055 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8055 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8055 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8055 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8055 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8056 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8056 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8056 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8056 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8056 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8057 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty (.split 0 ⟨false, 1459, 1280⟩ .leafEmpty .leafOk)) .leafEmpty)))

theorem fok_BN_8057 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8057 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8057 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8057 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8058 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ (.split 0 ⟨false, 1459, 1280⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 1459, 1280⟩ .leafEmpty (.split 3 ⟨false, 61097799, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 76498029, 256000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)))

theorem fok_BN_8058 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8058 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8058 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8058 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8059 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_8057 ft_BN_8058

theorem fok_BN_8059 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8059 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8057 fok_BN_8058

theorem fxok_BN_8059 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8059 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8057 fxok_BN_8058

@[expose] def ft_BN_8060 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8060 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8060 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8060 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8060 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8061 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_8059 ft_BN_8060

theorem fok_BN_8061 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8061 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8059 fok_BN_8060

theorem fxok_BN_8061 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8061 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8059 fxok_BN_8060

@[expose] def ft_BN_8062 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8056 ft_BN_8061

theorem fok_BN_8062 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8062 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8056 fok_BN_8061

theorem fxok_BN_8062 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8062 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8056 fxok_BN_8061

@[expose] def ft_BN_8063 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_8063 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8063 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8063 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8063 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8064 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1461, 1280⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty)))

theorem fok_BN_8064 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8064 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8064 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8064 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8065 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_8063 ft_BN_8064

theorem fok_BN_8065 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8065 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8063 fok_BN_8064

theorem fxok_BN_8065 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8065 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8063 fxok_BN_8064

@[expose] def ft_BN_8066 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8066 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8066 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8066 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8066 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8067 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_8065 ft_BN_8066

theorem fok_BN_8067 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8067 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8065 fok_BN_8066

theorem fxok_BN_8067 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_8067 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8065 fxok_BN_8066

@[expose] def ft_BN_8068 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ (.split 0 ⟨false, 1461, 1280⟩ .leafEmpty .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_8068 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8068 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8068 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8068 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8069 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ (.split 0 ⟨false, 1463, 1280⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ (.split 0 ⟨false, 1463, 1280⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_8069 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8069 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8069 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8069 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8070 : FiniteInitTree4 := .split 0 ⟨false, 731, 640⟩ ft_BN_8068 ft_BN_8069

theorem fok_BN_8070 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8070 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8068 fok_BN_8069

theorem fxok_BN_8070 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8070 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8068 fxok_BN_8069

@[expose] def ft_BN_8071 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1461, 1280⟩ (.split 3 ⟨false, 61032581, 128000000⟩ .leafEmpty (.split 1 ⟨false, 76498029, 256000000⟩ .leafEmpty .leafEmpty)) .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1461, 1280⟩ (.split 3 ⟨false, 61097799, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafEmpty .leafEmpty) .leafOk) .leafOk)) .leafEmpty))

theorem fok_BN_8071 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8071 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8071 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8071 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8072 : FiniteInitTree4 :=
  (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6417, 10240⟩ .leafEmpty (.split 0 ⟨false, 1463, 1280⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_8072 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8072 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8072 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8072 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8073 : FiniteInitTree4 := .split 0 ⟨false, 731, 640⟩ ft_BN_8071 ft_BN_8072

theorem fok_BN_8073 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8073 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8071 fok_BN_8072

theorem fxok_BN_8073 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8073 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨731, 640⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨731, 640⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8071 fxok_BN_8072

@[expose] def ft_BN_8074 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_8070 ft_BN_8073

theorem fok_BN_8074 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8074 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8070 fok_BN_8073

theorem fxok_BN_8074 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8074 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8070 fxok_BN_8073

@[expose] def ft_BN_8075 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8075 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8075 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8075 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8075 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8076 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_8074 ft_BN_8075

theorem fok_BN_8076 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8076 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8074 fok_BN_8075

theorem fxok_BN_8076 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8076 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8074 fxok_BN_8075

@[expose] def ft_BN_8077 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_8067 ft_BN_8076

theorem fok_BN_8077 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8077 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8067 fok_BN_8076

theorem fxok_BN_8077 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8077 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8067 fxok_BN_8076

@[expose] def ft_BN_8078 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_8062 ft_BN_8077

theorem fok_BN_8078 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8078 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8062 fok_BN_8077

theorem fxok_BN_8078 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8078 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8062 fxok_BN_8077

@[expose] def ft_BN_8079 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_8055 ft_BN_8078

theorem fok_BN_8079 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8079 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8055 fok_BN_8078

theorem fxok_BN_8079 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8079 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8055 fxok_BN_8078

@[expose] def ft_BN_8080 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_8054 ft_BN_8079

theorem fok_BN_8080 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8080 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8054 fok_BN_8079

theorem fxok_BN_8080 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_8080 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8054 fxok_BN_8079

@[expose] def ft_BN_8081 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8081 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8081 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8081 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8081 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8082 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6279, 10240⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_8082 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8082 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8082 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8082 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8083 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ (.split 0 ⟨false, 1457, 1280⟩ .leafOk .leafOk) .leafOk)) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_8083 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8083 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8083 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8083 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8084 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_8082 ft_BN_8083

theorem fok_BN_8084 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8084 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8082 fok_BN_8083

theorem fxok_BN_8084 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8084 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8082 fxok_BN_8083

@[expose] def ft_BN_8085 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8081 ft_BN_8084

theorem fok_BN_8085 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8085 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8081 fok_BN_8084

theorem fxok_BN_8085 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8085 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8081 fxok_BN_8084

@[expose] def ft_BN_8086 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_8086 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8086 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8086 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8086 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8087 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8085 ft_BN_8086

theorem fok_BN_8087 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8087 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8085 fok_BN_8086

theorem fxok_BN_8087 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8087 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8085 fxok_BN_8086

@[expose] def ft_BN_8088 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8088 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8088 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8088 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8088 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8089 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_8089 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8089 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8089 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8089 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8090 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)) .leafEmpty))

theorem fok_BN_8090 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8090 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8090 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8090 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8091 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_8089 ft_BN_8090

theorem fok_BN_8091 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8091 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8089 fok_BN_8090

theorem fxok_BN_8091 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8091 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8089 fxok_BN_8090

@[expose] def ft_BN_8092 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8088 ft_BN_8091

theorem fok_BN_8092 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8092 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8088 fok_BN_8091

theorem fxok_BN_8092 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8092 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8088 fxok_BN_8091

@[expose] def ft_BN_8093 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_8093 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8093 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8093 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8093 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8094 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8092 ft_BN_8093

theorem fok_BN_8094 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8094 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8092 fok_BN_8093

theorem fxok_BN_8094 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8094 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8092 fxok_BN_8093

@[expose] def ft_BN_8095 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_8087 ft_BN_8094

theorem fok_BN_8095 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8095 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8087 fok_BN_8094

theorem fxok_BN_8095 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8095 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8087 fxok_BN_8094

@[expose] def ft_BN_8096 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6371, 10240⟩ .leafOk (.split 0 ⟨false, 1457, 1280⟩ .leafEmpty .leafOk))) .leafEmpty) .leafOk) (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

theorem fok_BN_8096 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8096 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8096 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8096 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8097 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_8097 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8097 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8097 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8097 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8098 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8096 ft_BN_8097

theorem fok_BN_8098 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8098 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8096 fok_BN_8097

theorem fxok_BN_8098 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8098 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8096 fxok_BN_8097

@[expose] def ft_BN_8099 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18740481, 64000000⟩ .leafOk (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18740481, 64000000⟩ .leafOk .leafEmpty))

theorem fok_BN_8099 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8099 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8099 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8099 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8100 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_8098 ft_BN_8099

theorem fok_BN_8100 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8100 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8098 fok_BN_8099

theorem fxok_BN_8100 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8100 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8098 fxok_BN_8099

@[expose] def ft_BN_8101 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_8095 ft_BN_8100

theorem fok_BN_8101 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8101 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8095 fok_BN_8100

theorem fxok_BN_8101 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8101 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8095 fxok_BN_8100

@[expose] def ft_BN_8102 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8102 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8102 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8102 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8102 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8103 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_8101 ft_BN_8102

theorem fok_BN_8103 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8103 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8101 fok_BN_8102

theorem fxok_BN_8103 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8103 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8101 fxok_BN_8102

@[expose] def ft_BN_8104 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_8080 ft_BN_8103

theorem fok_BN_8104 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8104 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8080 fok_BN_8103

theorem fxok_BN_8104 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8104 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8080 fxok_BN_8103

end BerryEsseen.Data.Finite12To14.Floor12

end

module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 5988. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5902 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5902 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5902 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5902 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5902 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5903 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty))))

theorem fok_BN_5903 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5903 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5903 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5903 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5904 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5902 ft_BN_5903

theorem fok_BN_5904 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5904 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5902 fok_BN_5903

theorem fxok_BN_5904 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5904 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5902 fxok_BN_5903

@[expose] def ft_BN_5905 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5905 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5905 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5905 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5905 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5906 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5906 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5906 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5906 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5906 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5907 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_5907 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5907 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5907 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5907 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5908 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5906 ft_BN_5907

theorem fok_BN_5908 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5908 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5906 fok_BN_5907

theorem fxok_BN_5908 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5908 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5906 fxok_BN_5907

@[expose] def ft_BN_5909 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5905 ft_BN_5908

theorem fok_BN_5909 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5909 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5905 fok_BN_5908

theorem fxok_BN_5909 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5909 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5905 fxok_BN_5908

@[expose] def ft_BN_5910 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5904 ft_BN_5909

theorem fok_BN_5910 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5910 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5904 fok_BN_5909

theorem fxok_BN_5910 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5910 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5904 fxok_BN_5909

@[expose] def ft_BN_5911 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5911 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5911 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5911 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5911 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5912 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5912 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5912 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5912 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5912 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5913 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)))

theorem fok_BN_5913 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5913 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5913 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5913 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5914 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5912 ft_BN_5913

theorem fok_BN_5914 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5914 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5912 fok_BN_5913

theorem fxok_BN_5914 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5914 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5912 fxok_BN_5913

@[expose] def ft_BN_5915 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5911 ft_BN_5914

theorem fok_BN_5915 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5915 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5911 fok_BN_5914

theorem fxok_BN_5915 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5915 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5911 fxok_BN_5914

@[expose] def ft_BN_5916 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5916 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5916 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5916 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5916 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5917 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5727, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_5917 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5917 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5917 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5917 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5918 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)))

theorem fok_BN_5918 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5918 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5918 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5918 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5919 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5917 ft_BN_5918

theorem fok_BN_5919 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5919 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5917 fok_BN_5918

theorem fxok_BN_5919 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5919 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5917 fxok_BN_5918

@[expose] def ft_BN_5920 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5916 ft_BN_5919

theorem fok_BN_5920 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5920 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5916 fok_BN_5919

theorem fxok_BN_5920 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5920 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5916 fxok_BN_5919

@[expose] def ft_BN_5921 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5915 ft_BN_5920

theorem fok_BN_5921 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5921 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5915 fok_BN_5920

theorem fxok_BN_5921 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5921 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5915 fxok_BN_5920

@[expose] def ft_BN_5922 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5910 ft_BN_5921

theorem fok_BN_5922 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5922 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5910 fok_BN_5921

theorem fxok_BN_5922 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5922 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5910 fxok_BN_5921

@[expose] def ft_BN_5923 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_5923 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5923 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5923 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5923 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5924 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_5924 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5924 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5924 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5924 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5925 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5923 ft_BN_5924

theorem fok_BN_5925 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5925 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5923 fok_BN_5924

theorem fxok_BN_5925 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5925 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5923 fxok_BN_5924

@[expose] def ft_BN_5926 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5922 ft_BN_5925

theorem fok_BN_5926 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5926 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5922 fok_BN_5925

theorem fxok_BN_5926 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5926 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5922 fxok_BN_5925

@[expose] def ft_BN_5927 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5927 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5927 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5927 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5927 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5928 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_5928 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5928 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5928 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5928 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5929 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5929 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5929 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5929 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5929 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5930 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5930 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5930 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5930 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5930 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5931 : FiniteInitTree4 := .split 2 ⟨false, 2921, 5120⟩ ft_BN_5929 ft_BN_5930

theorem fok_BN_5931 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5931 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5929 fok_BN_5930

theorem fxok_BN_5931 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5931 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5929 fxok_BN_5930

@[expose] def ft_BN_5932 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5932 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5932 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5932 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5932 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5933 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_5931 ft_BN_5932

theorem fok_BN_5933 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5933 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5931 fok_BN_5932

theorem fxok_BN_5933 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5933 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5931 fxok_BN_5932

@[expose] def ft_BN_5934 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5928 ft_BN_5933

theorem fok_BN_5934 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5934 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5928 fok_BN_5933

theorem fxok_BN_5934 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5934 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5928 fxok_BN_5933

@[expose] def ft_BN_5935 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_5935 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5935 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5935 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5935 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5936 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_5936 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5936 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5936 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5936 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5937 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 1173, 2048⟩ .leafEmpty .leafOk))))

theorem fok_BN_5937 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5937 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5937 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5937 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5938 : FiniteInitTree4 := .split 2 ⟨false, 2921, 5120⟩ ft_BN_5936 ft_BN_5937

theorem fok_BN_5938 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5938 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5936 fok_BN_5937

theorem fxok_BN_5938 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5938 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5936 fxok_BN_5937

@[expose] def ft_BN_5939 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5939 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5939 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5939 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5939 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5940 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_5938 ft_BN_5939

theorem fok_BN_5940 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5940 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5938 fok_BN_5939

theorem fxok_BN_5940 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5940 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5938 fxok_BN_5939

@[expose] def ft_BN_5941 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5935 ft_BN_5940

theorem fok_BN_5941 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5941 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5935 fok_BN_5940

theorem fxok_BN_5941 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5941 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5935 fxok_BN_5940

@[expose] def ft_BN_5942 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5934 ft_BN_5941

theorem fok_BN_5942 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5942 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5934 fok_BN_5941

theorem fxok_BN_5942 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5942 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5934 fxok_BN_5941

@[expose] def ft_BN_5943 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5927 ft_BN_5942

theorem fok_BN_5943 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5943 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5927 fok_BN_5942

theorem fxok_BN_5943 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5943 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5927 fxok_BN_5942

@[expose] def ft_BN_5944 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5926 ft_BN_5943

theorem fok_BN_5944 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5944 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5926 fok_BN_5943

theorem fxok_BN_5944 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5944 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5926 fxok_BN_5943

@[expose] def ft_BN_5945 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5945 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5945 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5945 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5945 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5946 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5946 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5946 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5946 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5946 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5947 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_5947 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5947 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5947 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5947 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5948 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5946 ft_BN_5947

theorem fok_BN_5948 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5948 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5946 fok_BN_5947

theorem fxok_BN_5948 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5948 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5946 fxok_BN_5947

@[expose] def ft_BN_5949 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5945 ft_BN_5948

theorem fok_BN_5949 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5949 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5945 fok_BN_5948

theorem fxok_BN_5949 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5949 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5945 fxok_BN_5948

@[expose] def ft_BN_5950 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5950 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5950 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5950 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5950 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5951 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_5951 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5951 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5951 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5951 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5952 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_5952 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5952 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5952 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5952 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5953 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5951 ft_BN_5952

theorem fok_BN_5953 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5953 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5951 fok_BN_5952

theorem fxok_BN_5953 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5953 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5951 fxok_BN_5952

@[expose] def ft_BN_5954 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5950 ft_BN_5953

theorem fok_BN_5954 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5954 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5950 fok_BN_5953

theorem fxok_BN_5954 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5954 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5950 fxok_BN_5953

@[expose] def ft_BN_5955 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5949 ft_BN_5954

theorem fok_BN_5955 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5955 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5949 fok_BN_5954

theorem fxok_BN_5955 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5955 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5949 fxok_BN_5954

@[expose] def ft_BN_5956 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)

theorem fok_BN_5956 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5956 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5956 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5956 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5957 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5727, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5727, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5957 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5957 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5957 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5957 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5958 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 5773, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)))

theorem fok_BN_5958 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5958 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5958 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5958 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5959 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_5957 ft_BN_5958

theorem fok_BN_5959 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5959 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5957 fok_BN_5958

theorem fxok_BN_5959 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5959 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5957 fxok_BN_5958

@[expose] def ft_BN_5960 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5956 ft_BN_5959

theorem fok_BN_5960 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5960 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5956 fok_BN_5959

theorem fxok_BN_5960 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5960 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5956 fxok_BN_5959

@[expose] def ft_BN_5961 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_5961 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5961 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5961 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5961 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5962 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_5962 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5962 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5962 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5962 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5963 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5961 ft_BN_5962

theorem fok_BN_5963 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5963 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5961 fok_BN_5962

theorem fxok_BN_5963 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5963 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5961 fxok_BN_5962

@[expose] def ft_BN_5964 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5960 ft_BN_5963

theorem fok_BN_5964 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5964 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5960 fok_BN_5963

theorem fxok_BN_5964 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5964 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5960 fxok_BN_5963

@[expose] def ft_BN_5965 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5955 ft_BN_5964

theorem fok_BN_5965 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5965 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5955 fok_BN_5964

theorem fxok_BN_5965 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5965 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5955 fxok_BN_5964

@[expose] def ft_BN_5966 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_5966 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5966 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5966 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5966 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5967 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_5967 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5967 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5967 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5967 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5968 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5966 ft_BN_5967

theorem fok_BN_5968 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5968 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5966 fok_BN_5967

theorem fxok_BN_5968 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5968 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5966 fxok_BN_5967

@[expose] def ft_BN_5969 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5965 ft_BN_5968

theorem fok_BN_5969 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5969 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5965 fok_BN_5968

theorem fxok_BN_5969 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5969 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5965 fxok_BN_5968

@[expose] def ft_BN_5970 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

theorem fok_BN_5970 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5970 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5970 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5970 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5971 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5971 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5971 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5971 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5971 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5972 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5972 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5972 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5972 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5972 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5973 : FiniteInitTree4 := .split 2 ⟨false, 2921, 5120⟩ ft_BN_5971 ft_BN_5972

theorem fok_BN_5973 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5973 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5971 fok_BN_5972

theorem fxok_BN_5973 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5973 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5971 fxok_BN_5972

@[expose] def ft_BN_5974 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5974 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5974 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5974 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5974 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5975 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_5973 ft_BN_5974

theorem fok_BN_5975 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5975 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5973 fok_BN_5974

theorem fxok_BN_5975 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5975 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5973 fxok_BN_5974

@[expose] def ft_BN_5976 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)

theorem fok_BN_5976 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5976 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5976 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5976 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5977 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5975 ft_BN_5976

theorem fok_BN_5977 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5977 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5975 fok_BN_5976

theorem fxok_BN_5977 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5977 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5975 fxok_BN_5976

@[expose] def ft_BN_5978 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 5819, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_5978 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5978 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5978 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5978 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5979 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 1173, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 1173, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5979 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5979 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5979 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5979 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5980 : FiniteInitTree4 := .split 2 ⟨false, 2921, 5120⟩ ft_BN_5978 ft_BN_5979

theorem fok_BN_5980 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5980 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5978 fok_BN_5979

theorem fxok_BN_5980 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5980 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 2921, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2921, 5120⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5978 fxok_BN_5979

@[expose] def ft_BN_5981 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5981 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5981 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5981 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5981 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5982 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_5980 ft_BN_5981

theorem fok_BN_5982 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5982 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5980 fok_BN_5981

theorem fxok_BN_5982 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5982 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5980 fxok_BN_5981

@[expose] def ft_BN_5983 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty)

theorem fok_BN_5983 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5983 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5983 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5983 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5984 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5982 ft_BN_5983

theorem fok_BN_5984 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5984 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5982 fok_BN_5983

theorem fxok_BN_5984 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5984 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5982 fxok_BN_5983

@[expose] def ft_BN_5985 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5977 ft_BN_5984

theorem fok_BN_5985 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5985 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5977 fok_BN_5984

theorem fxok_BN_5985 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5985 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5977 fxok_BN_5984

@[expose] def ft_BN_5986 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_5970 ft_BN_5985

theorem fok_BN_5986 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5986 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5970 fok_BN_5985

theorem fxok_BN_5986 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5986 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5970 fxok_BN_5985

@[expose] def ft_BN_5987 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5969 ft_BN_5986

theorem fok_BN_5987 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5987 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5969 fok_BN_5986

theorem fxok_BN_5987 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5987 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5969 fxok_BN_5986

@[expose] def ft_BN_5988 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_5944 ft_BN_5987

theorem fok_BN_5988 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5988 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5944 fok_BN_5987

theorem fxok_BN_5988 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5988 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5944 fxok_BN_5987

end BerryEsseen.Data.Finite12To14.Floor12

end

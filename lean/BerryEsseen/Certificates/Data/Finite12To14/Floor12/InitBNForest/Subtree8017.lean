module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 8017. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7979 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8909409, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1587, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_7979 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7979 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7979 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7979 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7980 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8909409, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1587, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_7980 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7980 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7980 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7980 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7981 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7979 ft_BN_7980

theorem fok_BN_7981 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7981 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7979 fok_BN_7980

theorem fxok_BN_7981 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7981 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7979 fxok_BN_7980

@[expose] def ft_BN_7982 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7982 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7982 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7982 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7982 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7983 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_7983 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7983 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7983 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7983 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7984 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk))

theorem fok_BN_7984 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7984 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7984 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7984 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7985 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6279, 10240⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_7985 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7985 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7985 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7985 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7986 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6106519, 12800000⟩ .leafOk (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_7986 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7986 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7986 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7986 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7987 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7985 ft_BN_7986

theorem fok_BN_7987 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7987 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7985 fok_BN_7986

theorem fxok_BN_7987 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7987 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7985 fxok_BN_7986

@[expose] def ft_BN_7988 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7984 ft_BN_7987

theorem fok_BN_7988 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7988 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7984 fok_BN_7987

theorem fxok_BN_7988 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7988 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7984 fxok_BN_7987

@[expose] def ft_BN_7989 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7983 ft_BN_7988

theorem fok_BN_7989 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7989 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7983 fok_BN_7988

theorem fxok_BN_7989 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7989 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7983 fxok_BN_7988

@[expose] def ft_BN_7990 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7990 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7990 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7990 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7990 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7991 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_7989 ft_BN_7990

theorem fok_BN_7991 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7991 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7989 fok_BN_7990

theorem fxok_BN_7991 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7991 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7989 fxok_BN_7990

@[expose] def ft_BN_7992 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7982 ft_BN_7991

theorem fok_BN_7992 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7992 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7982 fok_BN_7991

theorem fxok_BN_7992 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7992 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7982 fxok_BN_7991

@[expose] def ft_BN_7993 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7993 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7993 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7993 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7993 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7994 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3151, 5120⟩ .leafOk (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 30663031, 64000000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_7994 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7994 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7994 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7994 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7995 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6279, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 61163017, 128000000⟩ .leafOk .leafOk)) .leafEmpty)) .leafOk)) .leafEmpty)

theorem fok_BN_7995 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7995 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7995 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7995 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7996 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ .leafOk (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6279, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 12245647, 25600000⟩ .leafOk .leafOk))) .leafOk)))

theorem fok_BN_7996 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7996 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7996 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7996 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7997 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafOk))

theorem fok_BN_7997 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7997 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7997 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7997 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7998 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 1265, 2048⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 12245647, 25600000⟩ (.split 1 ⟨false, 72811377, 256000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty) (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk)))

theorem fok_BN_7998 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7998 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7998 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7998 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7999 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7997 ft_BN_7998

theorem fok_BN_7999 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7999 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7997 fok_BN_7998

theorem fxok_BN_7999 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7999 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7997 fxok_BN_7998

@[expose] def ft_BN_8000 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7996 ft_BN_7999

theorem fok_BN_8000 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8000 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7996 fok_BN_7999

theorem fxok_BN_8000 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8000 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7996 fxok_BN_7999

@[expose] def ft_BN_8001 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7995 ft_BN_8000

theorem fok_BN_8001 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8001 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7995 fok_BN_8000

theorem fxok_BN_8001 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8001 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7995 fxok_BN_8000

@[expose] def ft_BN_8002 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_8002 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8002 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8002 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8002 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8003 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_8003 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8003 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8003 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8003 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8004 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_8002 ft_BN_8003

theorem fok_BN_8004 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8004 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8002 fok_BN_8003

theorem fxok_BN_8004 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8004 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8002 fxok_BN_8003

@[expose] def ft_BN_8005 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8001 ft_BN_8004

theorem fok_BN_8005 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8005 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8001 fok_BN_8004

theorem fxok_BN_8005 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8005 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8001 fxok_BN_8004

@[expose] def ft_BN_8006 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7994 ft_BN_8005

theorem fok_BN_8006 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8006 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7994 fok_BN_8005

theorem fxok_BN_8006 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8006 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7994 fxok_BN_8005

@[expose] def ft_BN_8007 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8007 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8007 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8007 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8007 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8008 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30597813, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_8008 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8008 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8008 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8008 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8009 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) .leafEmpty))

theorem fok_BN_8009 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8009 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8009 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8009 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8010 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8008 ft_BN_8009

theorem fok_BN_8010 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8010 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8008 fok_BN_8009

theorem fxok_BN_8010 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8010 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8008 fxok_BN_8009

@[expose] def ft_BN_8011 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_8007 ft_BN_8010

theorem fok_BN_8011 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8011 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8007 fok_BN_8010

theorem fxok_BN_8011 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8011 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8007 fxok_BN_8010

@[expose] def ft_BN_8012 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_8006 ft_BN_8011

theorem fok_BN_8012 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8012 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8006 fok_BN_8011

theorem fxok_BN_8012 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8012 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8006 fxok_BN_8011

@[expose] def ft_BN_8013 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7993 ft_BN_8012

theorem fok_BN_8013 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8013 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7993 fok_BN_8012

theorem fxok_BN_8013 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8013 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7993 fxok_BN_8012

@[expose] def ft_BN_8014 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7992 ft_BN_8013

theorem fok_BN_8014 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8014 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7992 fok_BN_8013

theorem fxok_BN_8014 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8014 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7992 fxok_BN_8013

@[expose] def ft_BN_8015 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_7981 ft_BN_8014

theorem fok_BN_8015 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8015 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7981 fok_BN_8014

theorem fxok_BN_8015 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8015 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7981 fxok_BN_8014

@[expose] def ft_BN_8016 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8016 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8016 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8016 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8016 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8017 : FiniteInitTree4 := .split 2 ⟨false, 161, 256⟩ ft_BN_8015 ft_BN_8016

theorem fok_BN_8017 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8017 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8015 fok_BN_8016

theorem fxok_BN_8017 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8017 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8015 fxok_BN_8016

end BerryEsseen.Data.Finite12To14.Floor12

end

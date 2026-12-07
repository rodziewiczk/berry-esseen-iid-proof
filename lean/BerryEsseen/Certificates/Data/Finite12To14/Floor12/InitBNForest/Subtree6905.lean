module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 6905. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_6905 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_6905 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_6905 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6905 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_6905 = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor12

end

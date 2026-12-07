module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 5713. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5713 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5713 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5713 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5713 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5713 = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor12

end

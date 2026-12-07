module

public import BerryEsseen.Certificates.Data.CompactPrawitzRows00
public import BerryEsseen.Certificates.Data.CompactPrawitzRows01
public import BerryEsseen.Certificates.Data.CompactPrawitzRows02
public import BerryEsseen.Certificates.Data.CompactPrawitzRows03
public import BerryEsseen.Certificates.Data.CompactPrawitzRows04
public import BerryEsseen.Certificates.Data.CompactPrawitzRows05
public import BerryEsseen.Certificates.Data.CompactPrawitzRows06
public import BerryEsseen.Certificates.Data.CompactPrawitzRows07
public import BerryEsseen.Certificates.Data.CompactPrawitzRows08
public import BerryEsseen.Certificates.Data.CompactPrawitzRows09
public import BerryEsseen.Certificates.Data.CompactPrawitzRows10
public import BerryEsseen.Certificates.Data.CompactPrawitzRows11
public import BerryEsseen.Certificates.Data.CompactPrawitzRows12
public import BerryEsseen.Certificates.Data.CompactPrawitzRows13
public import BerryEsseen.Certificates.Data.CompactPrawitzRows14
public import BerryEsseen.Certificates.Data.CompactPrawitzRows15
public import BerryEsseen.Certificates.Data.CompactPrawitzRows16
public import BerryEsseen.Certificates.Data.CompactPrawitzRows17
public import BerryEsseen.Certificates.Data.CompactPrawitzRows18
public import BerryEsseen.Certificates.Data.CompactPrawitzRows19
public import BerryEsseen.Certificates.Data.CompactPrawitzRows20
public import BerryEsseen.Certificates.Data.CompactPrawitzRows21
public import BerryEsseen.Certificates.Data.CompactPrawitzRows22
public import BerryEsseen.Certificates.Data.CompactPrawitzRows23
public import BerryEsseen.Certificates.Data.CompactPrawitzRows24
public import BerryEsseen.Certificates.Data.CompactPrawitzRows25
public import BerryEsseen.Certificates.Data.CompactPrawitzRows26
public import BerryEsseen.Certificates.Data.CompactPrawitzRows27
public import BerryEsseen.Certificates.Data.CompactPrawitzRows28

/-! # Complete parameter cover for the uniform Prawitz estimate -/

@[expose] public section
namespace BerryEsseen

theorem uniformPrawitzCap_le_on_compact :
    ∀ a ∈ Set.Icc (1/100 : ℝ) (4/3), uniformPrawitzCap a ≤ 4097/10000 :=
  compactCap_full_of_ticks
    (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join compactPrawitzRows00 (CompactCapOn.join compactPrawitzRows01 compactPrawitzRows02)) (CompactCapOn.join (CompactCapOn.join compactPrawitzRows03 compactPrawitzRows04) (CompactCapOn.join compactPrawitzRows05 compactPrawitzRows06))) (CompactCapOn.join (CompactCapOn.join compactPrawitzRows07 (CompactCapOn.join compactPrawitzRows08 compactPrawitzRows09)) (CompactCapOn.join (CompactCapOn.join compactPrawitzRows10 compactPrawitzRows11) (CompactCapOn.join compactPrawitzRows12 compactPrawitzRows13)))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join compactPrawitzRows14 (CompactCapOn.join compactPrawitzRows15 compactPrawitzRows16)) (CompactCapOn.join (CompactCapOn.join compactPrawitzRows17 compactPrawitzRows18) (CompactCapOn.join compactPrawitzRows19 compactPrawitzRows20))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join compactPrawitzRows21 compactPrawitzRows22) (CompactCapOn.join compactPrawitzRows23 compactPrawitzRows24)) (CompactCapOn.join (CompactCapOn.join compactPrawitzRows25 compactPrawitzRows26) (CompactCapOn.join compactPrawitzRows27 compactPrawitzRows28)))))

end BerryEsseen

module

public import Step15.CountPlacement.Strip334

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip334

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (167/420), (67/168), (-1/2), (-5086723723/10000000000), (18964196037/10000000000), (-33750000000000000000000/132749372239983341631089), 2⟩],
   [⟨6, (167/420), (223/560), 0, 0, (18959417253/10000000000), (3906250000000000000/276491501607547119117), 2⟩, ⟨6, (223/560), (67/168), 0, 0, (18964196037/10000000000), (19531250000000000000/2074208941673882824923), 2⟩],
   (4188975000000/68926296405769)⟩

theorem checked2 : input2.check 15 strip334Cell2 strip334Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (167/420), (223/560), 0, 0, (18959417253/10000000000), (3906250000000000000/276491501607547119117), 2⟩, ⟨6, (223/560), (67/168), 0, 0, (18964196037/10000000000), (19531250000000000000/2074208941673882824923), 2⟩],
   [⟨6, (167/420), (67/168), (1/2), (2489809043/5000000000), (18964196037/10000000000), (566406250000000000000/2074208941673882824923), 3⟩],
   (5948526916858504041/17231574101442250000)⟩

theorem checked3 : input3.check 15 strip334Cell3 strip334Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip334Box1.domain 15)
  | 2 => some ⟨strip334Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip334Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip334Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip334

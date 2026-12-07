module

public import Step15.CountPlacement.Strip389

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip389

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (389/840), (13/28), (-1/2), (-5068657853/10000000000), (9657726631/5000000000), (-32500000000000000000000/135208172828249278936563), 2⟩],
   [⟨7, (389/840), (779/1680), 0, 0, (19313788539/10000000000), (48828125000000000000/2112445621630830763557), 2⟩, ⟨7, (779/1680), (13/28), 0, 0, (9657726631/5000000000), (19531250000000000000/1056313850432774007501), 2⟩],
   (5026770000000/58320155013241)⟩

theorem checked0 : input0.check 15 strip389Cell0 strip389Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (389/840), (779/1680), 0, 0, (19313788539/10000000000), (48828125000000000000/2112445621630830763557), 2⟩, ⟨7, (779/1680), (13/28), 0, 0, (9657726631/5000000000), (19531250000000000000/1056313850432774007501), 2⟩],
   [⟨7, (389/840), (13/28), (1/2), (998458867/2000000000), (9657726631/5000000000), (97656250000000000000/352104616810924669167), 3⟩],
   (381485266510862218887/729001937665512500000)⟩

theorem checked1 : input1.check 15 strip389Cell1 strip389Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip389Box0.domain 15)
  | 0 => some ⟨strip389Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip389Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip389Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip389

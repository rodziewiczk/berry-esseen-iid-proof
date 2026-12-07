module

public import Eighteen.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip249

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (83/280), (26758462203707/90000000000000), 0, (32258991/2000000000), (193921307/100000000), (-3516924407414000000000/19392130696285211308641), 2⟩],
   [⟨5, (83/280), (26758462203707/90000000000000), (1/2), (2603795597/5000000000), (193921307/100000000), (77243520447187500/1010006807319397019), 2⟩],
   (458792500000/1333430606751)⟩

theorem checked12 : input12.check 18 strip249Cell12 strip249Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (83/280), (25/84), (-1/2), (-4360845667/10000000000), (9698911153/5000000000), (25000000000000000000/339461890408903699899), 2⟩],
   [⟨6, (83/280), (25/84), 0, (1057441901/10000000000), (9698911153/5000000000), (12500000000000000000/37717987823211522211), 3⟩],
   (3166283291923509443/2666861213502000000)⟩

theorem checked13 : input13.check 18 strip249Cell13 strip249Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip249Box2.domain 18)
  | 12 => some ⟨strip249Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip249Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip249Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip249

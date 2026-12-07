module

public import Eighteen.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip236

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (59/210), (79/280), 0, (33605237/1250000000), (19093686851/10000000000), (-500000000000000000000/12150527993215174153647), 2⟩],
   [⟨5, (59/210), (79/280), (1/4), (175113011/625000000), (19093686851/10000000000), (3000000000000000000/33413951988774225869), 2⟩],
   (2423621250000/5720396122379)⟩

theorem checked16 : input16.check 18 strip236Cell16 strip236Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨5, (59/210), (79/280), (1/4), (175113011/625000000), (19093686851/10000000000), (3000000000000000000/33413951988774225869), 2⟩],
   [⟨5, (59/210), (79/280), (1/2), (5305214353/10000000000), (19093686851/10000000000), (7375000000000000000/33413951988774225869), 3⟩],
   (5565352500000/5720396122379)⟩

theorem checked17 : input17.check 18 strip236Cell17 strip236Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (59/210), (79/280), (-1/2), (-3733345237/10000000000), (19093686851/10000000000), (7375000000000000000/33413951988774225869), 3⟩],
   [⟨6, (59/210), (79/280), 0, (1873193823/10000000000), (19093686851/10000000000), (375000000000000000/777068650901726183), 3⟩],
   (162010236660621000309/114407922447580000000)⟩

theorem checked18 : input18.check 18 strip236Cell18 strip236Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip236Box2.domain 18)
  | 16 => some ⟨strip236Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip236Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip236Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip236Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip236

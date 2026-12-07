module

public import Step16.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip273

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (13/40), (137/420), 0, (274857/125000000), (18752717113/10000000000), (-5750000000/49225882419), 2⟩],
   [⟨5, (13/40), (137/420), (1/2), (5073614927/10000000000), (18752717113/10000000000), (59000000000000000000000/393807059436098451764859), 2⟩],
   (159580000000/273999287133)⟩

theorem checked23 : input23.check 16 strip273Cell23 strip273Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (13/40), (137/420), (-1/2), (-1063067101/2500000000), (18752717113/10000000000), (59000000000000000000000/393807059436098451764859), 2⟩],
   [⟨6, (13/40), (137/420), 0, (1242416779/10000000000), (18752717113/10000000000), (164000000000000000000000/393807059436098451764859), 3⟩],
   (4723999023848557/4281238861453125)⟩

theorem checked24 : input24.check 16 strip273Cell24 strip273Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip273Box2.domain 16)
  | 23 => some ⟨strip273Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip273Cell24, input24.certify checked24⟩
  | _ => none

theorem covers2 : strip273Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip273

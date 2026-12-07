module

public import Step16.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip270

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(7/8),
   [(-3/8), (9235/8192)],
   [⟨5, (9/28), (271/840), 0, (13708187/2500000000), (18699133573/10000000000), (-8500000000/98170451253), 2⟩],
   [⟨5, (9/28), (271/840), (1/2), (5101805169/10000000000), (18699133573/10000000000), (35500000000000000000000/196340902548049085225637), 2⟩],
   (139632500000/199653139107)⟩

theorem checked15 : input15.check 16 strip270Cell15 strip270Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨6, (9/28), (271/840), (-1/2), (-64456157/156250000), (18699133573/10000000000), (35500000000000000000000/196340902548049085225637), 2⟩],
   [⟨6, (9/28), (271/840), 0, (351813231/2500000000), (18699133573/10000000000), (88000000000000000000000/196340902548049085225637), 3⟩],
   (1410806080301884021/1247832119418750000)⟩

theorem checked16 : input16.check 16 strip270Cell16 strip270Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip270Box2.domain 16)
  | 15 => some ⟨strip270Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip270Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip270Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip270

module

public import Seventeen.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip277

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input56 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (277/840), (139/420), (-1/2), (-240121027/500000000), (3880303773/2000000000), (-1656250000000000000000/25464493507186046530833), 2⟩],
   [⟨6, (277/840), (139/420), 0, (440648373/10000000000), (3880303773/2000000000), (7850000000000000000000/40743189620166077938089), 2⟩],
   (55462029000000/73316708562119)⟩

theorem checked56 : input56.check 17 strip277Cell56 strip277Box2.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (277/840), (139/420), 0, (440648373/10000000000), (3880303773/2000000000), (7850000000000000000000/40743189620166077938089), 2⟩],
   [⟨6, (277/840), (139/420), (1/2), (338854531/625000000), (3880303773/2000000000), (18350000000000000000000/40743189620166077938089), 3⟩],
   (201322504947712152123/183291771405297500000)⟩

theorem checked57 : input57.check 17 strip277Cell57 strip277Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip277Box2.domain 17)
  | 56 => some ⟨strip277Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip277Cell57, input57.certify checked57⟩
  | _ => none

theorem covers2 : strip277Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip277

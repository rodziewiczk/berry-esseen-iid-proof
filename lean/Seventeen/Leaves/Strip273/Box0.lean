module

public import Seventeen.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip273

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (13/40), (137/420), (-1/2), (-940641339/2000000000), (4832464589/2500000000), (-109750000000000000000000/202963512727739876327523), 3⟩],
   [⟨5, (13/40), (137/420), 0, (726307/312500000), (4832464589/2500000000), (-57250000000000000000000/202963512727739876327523), 2⟩],
   (-462668144242253492180917804360731/514787731573534280468750000000000)⟩

theorem checked0 : input0.check 17 strip273Cell0 strip273Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (13/40), (137/420), 0, (726307/312500000), (4832464589/2500000000), (-57250000000000000000000/202963512727739876327523), 2⟩],
   [⟨5, (13/40), (137/420), (1/4), (4051187/16000000), (4832464589/2500000000), (-31000000000000000000000/202963512727739876327523), 2⟩],
   (-1031296260879528758713/1658840466497095080000)⟩

theorem checked1 : input1.check 17 strip273Cell1 strip273Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip273Box0.domain 17)
  | 0 => some ⟨strip273Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip273Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip273Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip273

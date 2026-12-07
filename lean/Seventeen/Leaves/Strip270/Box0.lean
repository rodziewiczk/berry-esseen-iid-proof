module

public import Seventeen.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip270

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (9/28), (271/840), (-1/2), (-4737451451/10000000000), (4818656427/2500000000), (-206750000000000000000000/404767139830603766548101), 3⟩],
   [⟨5, (9/28), (271/840), 0, (2423419/1250000000), (4818656427/2500000000), (-9250000000000000000000/36797012711873069686191), 2⟩],
   (-353962416446044815305998616917645789/443207069518273934765625000000000000)⟩

theorem checked0 : input0.check 17 strip270Cell0 strip270Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (9/28), (271/840), 0, (2423419/1250000000), (4818656427/2500000000), (-9250000000000000000000/36797012711873069686191), 2⟩],
   [⟨5, (9/28), (271/840), (1/4), (2530671061/10000000000), (4818656427/2500000000), (-49250000000000000000000/404767139830603766548101), 2⟩],
   (-1908868159783105336109581/3023138747872015891875000)⟩

theorem checked1 : input1.check 17 strip270Cell1 strip270Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip270Box0.domain 17)
  | 0 => some ⟨strip270Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip270Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip270Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip270

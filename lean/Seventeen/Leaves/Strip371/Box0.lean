module

public import Seventeen.CountPlacement.Strip371

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip371

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (53/120), (99/224), 0, 0, (20476185069/10000000000), (-195312500000000000000/778985301527010225879), 2⟩, ⟨7, (99/224), (743/1680), 0, 0, (4095523073/2000000000), (-108875000000000000000000/430029922595326047554637), 2⟩, ⟨7, (743/1680), (1487/3360), 0, 0, (20479038207/10000000000), (-109937500000000000000000/430059802288253275135767), 2⟩, ⟨7, (1487/3360), (31/70), 0, 0, (20480453599/10000000000), (-18500000000000000000000/71681587586948554571433), 2⟩],
   [⟨7, (53/120), (31/70), (1/2), (1245274129/2500000000), (20480453599/10000000000), (-1000000000000000000000/71681587586948554571433), 2⟩],
   (-374952682460177606722535544598674071/28713303030991502257812500000000000000)⟩

theorem checked0 : input0.check 17 strip371Cell0 strip371Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨8, (53/120), (31/70), (-1/2), (-310157107/625000000), (20480453599/10000000000), (-1000000000000000000000/71681587586948554571433), 2⟩],
   [⟨8, (53/120), (31/70), 0, (24111789/1000000000), (20480453599/10000000000), (3300000000000000000000/14336317520279361919949), 3⟩],
   (3241325923347334383/5510547928293125000)⟩

theorem checked1 : input1.check 17 strip371Cell1 strip371Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip371Box0.domain 17)
  | 0 => some ⟨strip371Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip371Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip371Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip371

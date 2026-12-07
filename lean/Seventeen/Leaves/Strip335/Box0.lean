module

public import Seventeen.CountPlacement.Strip335

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip335

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (67/168), (671/1680), 0, 0, (20193984667/10000000000), (-165875000000000000000000/424073677990916445924201), 2⟩, ⟨6, (671/1680), (2/5), 0, 0, (20199009877/10000000000), (-1600000000000000000000/4039801974877154693449), 2⟩],
   [⟨6, (67/168), (2/5), (1/2), (320179703/625000000), (20199009877/10000000000), (-600000000000000000000/4039801974877154693449), 2⟩],
   (-26872744156272887269588396339816537/60784967601110284035000000000000000)⟩

theorem checked0 : input0.check 17 strip335Cell0 strip335Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (67/168), (2/5), (-1/2), (-5085654273/10000000000), (20199009877/10000000000), (-600000000000000000000/4039801974877154693449), 2⟩],
   [⟨7, (67/168), (2/5), 0, (6121411/2000000000), (20199009877/10000000000), (500000000000000000000/5049752469628444518087), 2⟩],
   (122766000000/328067802187)⟩

theorem checked1 : input1.check 17 strip335Cell1 strip335Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (67/168), (2/5), 0, (6121411/2000000000), (20199009877/10000000000), (500000000000000000000/5049752469628444518087), 2⟩],
   [⟨7, (67/168), (2/5), (1/2), (5018444857/10000000000), (20199009877/10000000000), (250000000000000000000/721393209946920645441), 3⟩],
   (493551956990891736/640757426146484375)⟩

theorem checked2 : input2.check 17 strip335Cell2 strip335Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip335Box0.domain 17)
  | 0 => some ⟨strip335Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip335Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip335Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip335Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip335

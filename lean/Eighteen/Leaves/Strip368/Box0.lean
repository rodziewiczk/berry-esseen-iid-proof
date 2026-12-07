module

public import Eighteen.CountPlacement.Strip368

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip368

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (46/105), (123/280), 0, (7885211/2500000000), (10528114693/5000000000), (-63500000000000000000000/147393605681596600266213), 3⟩],
   [⟨7, (46/105), (123/280), (1/2), (2606218071/5000000000), (10528114693/5000000000), (-9500000000000000000000/49131201893865533422071), 2⟩],
   (-3598089604126306777243167663378294435177/5931780799198701360800000000000000000000)⟩

theorem checked0 : input0.check 18 strip368Cell0 strip368Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (46/105), (123/280), (-1/2), (-5137806603/10000000000), (10528114693/5000000000), (-9500000000000000000000/49131201893865533422071), 2⟩],
   [⟨8, (46/105), (737/1680), 0, 0, (21053124617/10000000000), (90625000000000000000/1842148404130593754503), 2⟩, ⟨8, (737/1680), (123/280), 0, 0, (10528114693/5000000000), (40625000000000000000/921210035695811413013), 2⟩],
   (125669250000/673279622357)⟩

theorem checked1 : input1.check 18 strip368Cell1 strip368Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (46/105), (737/1680), 0, 0, (21053124617/10000000000), (90625000000000000000/1842148404130593754503), 2⟩, ⟨8, (737/1680), (123/280), 0, 0, (10528114693/5000000000), (40625000000000000000/921210035695811413013), 2⟩],
   [⟨8, (46/105), (123/280), (1/2), (2462390021/5000000000), (10528114693/5000000000), (259375000000000000000/921210035695811413013), 3⟩],
   (638239608509881647843/1077247395771200000000)⟩

theorem checked2 : input2.check 18 strip368Cell2 strip368Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip368Box0.domain 18)
  | 0 => some ⟨strip368Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip368Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip368Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip368Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip368

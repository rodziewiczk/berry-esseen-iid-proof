module

public import Step16.CountPlacement.Strip284

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip284

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (71/210), (19/56), (-1/2), (-4827456567/10000000000), (4734669137/2500000000), (-1015625000/2071417747), 3⟩],
   [⟨5, (71/210), (569/1680), 0, 0, (2366322239/1250000000), (-2000000000/9035048547), 2⟩, ⟨5, (569/1680), (19/56), 0, 0, (4734669137/2500000000), (-468750000/2071417747), 2⟩],
   (-20868528005694615689924821955868877/30910129164596347200000000000000000)⟩

theorem checked0 : input0.check 16 strip284Cell0 strip284Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (71/210), (569/1680), 0, 0, (2366322239/1250000000), (-2000000000/9035048547), 2⟩, ⟨5, (569/1680), (19/56), 0, 0, (4734669137/2500000000), (-468750000/2071417747), 2⟩],
   [⟨5, (71/210), (19/56), (1/4), (2482082949/10000000000), (4734669137/2500000000), (-195312500/2071417747), 2⟩],
   (-80478742616887949780173/128792204852484780000000)⟩

theorem checked1 : input1.check 16 strip284Cell1 strip284Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip284Box0.domain 16)
  | 0 => some ⟨strip284Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip284Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip284Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip284

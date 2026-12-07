module

public import Step15.CountPlacement.Strip332

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip332

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨5, (83/210), (111/280), 0, (179714727/10000000000), (2368113169/1250000000), (-8281250000000000000000/16576792182146084234759), 3⟩],
   [⟨5, (83/210), (111/280), (1/2), (5358891741/10000000000), (2368113169/1250000000), (-3906250000000000000000/16576792182146084234759), 2⟩],
   (-78838570886801615506011527210519446257/115820334630363812322250000000000000000)⟩

theorem checked0 : input0.check 15 strip332Cell0 strip332Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (83/210), (111/280), (-1/2), (-635018749/1250000000), (2368113169/1250000000), (-3906250000000000000000/16576792182146084234759), 2⟩],
   [⟨6, (83/210), (19/48), 0, 0, (947000473/500000000), (3906250000000000000/118375059140201642427), 2⟩, ⟨6, (19/48), (111/280), 0, 0, (2368113169/1250000000), (39062500000000000000/1381399348794935397669), 2⟩],
   (-35750129384432596831380711/59300011330746271908992000)⟩

theorem checked1 : input1.check 15 strip332Cell1 strip332Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip332Box0.domain 15)
  | 0 => some ⟨strip332Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip332Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip332Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip332

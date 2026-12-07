module

public import Step15.CountPlacement.Strip332

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip332

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (83/210), (111/280), (-1/2), (-635018749/1250000000), (2368113169/1250000000), (-3906250000000000000000/16576792182146084234759), 2⟩],
   [⟨6, (83/210), (19/48), 0, 0, (947000473/500000000), (3906250000000000000/118375059140201642427), 2⟩, ⟨6, (19/48), (111/280), 0, 0, (2368113169/1250000000), (39062500000000000000/1381399348794935397669), 2⟩],
   (3141731250000/25767567924883)⟩

theorem checked2 : input2.check 15 strip332Cell2 strip332Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (83/210), (19/48), 0, 0, (947000473/500000000), (3906250000000000000/118375059140201642427), 2⟩, ⟨6, (19/48), (111/280), 0, 0, (2368113169/1250000000), (39062500000000000000/1381399348794935397669), 2⟩],
   [⟨6, (83/210), (111/280), (1/2), (2498593743/5000000000), (2368113169/1250000000), (1210937500000000000000/4144198046384806193007), 3⟩],
   (28567769240781534267/82456217359625600000)⟩

theorem checked3 : input3.check 15 strip332Cell3 strip332Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip332Box1.domain 15)
  | 2 => some ⟨strip332Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip332Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip332Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip332

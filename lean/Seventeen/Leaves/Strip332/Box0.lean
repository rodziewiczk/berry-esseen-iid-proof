module

public import Seventeen.CountPlacement.Strip332

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip332

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (83/210), (19/48), 0, 0, (4032635959/2000000000), (-10937500000000000000000/30244769690637993477657), 2⟩, ⟨6, (19/48), (111/280), 0, 0, (2016839187/1000000000), (-6468750000000000000000/17647342885640548085929), 2⟩],
   [⟨6, (83/210), (111/280), (1/2), (2537546423/5000000000), (2016839187/1000000000), (-2093750000000000000000/17647342885640548085929), 2⟩],
   (-130838047858240513019727793801092336097/377538999243315565203750000000000000000)⟩

theorem checked0 : input0.check 17 strip332Cell0 strip332Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (83/210), (111/280), (-1/2), (-1264578987/2500000000), (2016839187/1000000000), (-2093750000000000000000/17647342885640548085929), 2⟩],
   [⟨7, (83/210), (111/280), 0, (86277437/10000000000), (2016839187/1000000000), (9125000000000000000000/70589371557010182470727), 2⟩],
   (12357476250000/25767567924883)⟩

theorem checked1 : input1.check 17 strip332Cell1 strip332Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (83/210), (111/280), 0, (86277437/10000000000), (2016839187/1000000000), (9125000000000000000000/70589371557010182470727), 2⟩],
   [⟨7, (83/210), (111/280), (1/2), (1012565793/2000000000), (2016839187/1000000000), (8875000000000000000000/23529790519003394156909), 3⟩],
   (405821570868138199887/515351358497660000000)⟩

theorem checked2 : input2.check 17 strip332Cell2 strip332Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip332Box0.domain 17)
  | 0 => some ⟨strip332Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip332Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip332Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip332Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip332

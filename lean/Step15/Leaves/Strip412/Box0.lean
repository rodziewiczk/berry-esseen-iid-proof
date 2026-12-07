module

public import Step15.CountPlacement.Strip412

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip412

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (103/210), (55/112), 0, 0, (19361828967/10000000000), (-12812500000000000000000/67766401374274293948579), 2⟩, ⟨7, (55/112), (59/120), 0, 0, (19362226973/10000000000), (-1250000000000000000000/6454075657070647553983), 2⟩],
   [⟨7, (103/210), (59/120), (1/2), (203736309/400000000), (19362226973/10000000000), (9765625000000000000/151267398242890041513), 2⟩],
   (523621875000/2295625113277)⟩

theorem checked0 : input0.check 15 strip412Cell0 strip412Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨8, (103/210), (59/120), (-1/2), (-4708790033/10000000000), (19362226973/10000000000), (9765625000000000000/151267398242890041513), 2⟩],
   [⟨8, (103/210), (59/120), 0, (537368243/10000000000), (19362226973/10000000000), (48828125000000000000/151267398242890041513), 3⟩],
   (1976451682760700453/4832894975320000000)⟩

theorem checked1 : input1.check 15 strip412Cell1 strip412Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip412Box0.domain 15)
  | 0 => some ⟨strip412Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip412Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip412Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip412

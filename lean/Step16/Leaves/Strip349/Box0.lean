module

public import Step16.CountPlacement.Strip349

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip349

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (349/840), (233/560), 0, 0, (19716226613/10000000000), (-500000000/1500147677), 2⟩, ⟨6, (233/560), (5/12), 0, 0, (2465033243/1250000000), (-1000000000/2958039891), 2⟩],
   [⟨6, (349/840), (5/12), (1/2), (631872239/1250000000), (2465033243/1250000000), (-250000000/2958039891), 2⟩],
   (-2036388334589316804150776665125623938107/8833990915676177424635000000000000000000)⟩

theorem checked0 : input0.check 16 strip349Cell0 strip349Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (349/840), (5/12), (-1/2), (-1255447057/2500000000), (2465033243/1250000000), (-250000000/2958039891), 2⟩],
   [⟨7, (349/840), (5/12), 0, (7671731/500000000), (2465033243/1250000000), (5000000000000000000000/29580398916007395099729), 3⟩],
   (495974640000000/844463907485857)⟩

theorem checked1 : input1.check 16 strip349Cell1 strip349Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (349/840), (5/12), 0, (7671731/500000000), (2465033243/1250000000), (5000000000000000000000/29580398916007395099729), 3⟩],
   [⟨7, (349/840), (5/12), (1/2), (2552303019/5000000000), (2465033243/1250000000), (12500000000000000000000/29580398916007395099729), 3⟩],
   (1508394650715490308309/2111159768714642500000)⟩

theorem checked2 : input2.check 16 strip349Cell2 strip349Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip349Box0.domain 16)
  | 0 => some ⟨strip349Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip349Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip349Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip349Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip349

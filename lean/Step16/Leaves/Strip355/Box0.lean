module

public import Step16.CountPlacement.Strip355

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip355

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (71/168), (237/560), 0, 0, (9881375493/5000000000), (-6750000000/17292407111), 2⟩, ⟨6, (237/560), (89/210), 0, 0, (9883218329/5000000000), (-10250000000/25943448111), 2⟩],
   [⟨6, (71/168), (89/210), (1/2), (2574592399/5000000000), (9883218329/5000000000), (-3687500000/25943448111), 2⟩],
   (-18118193815696168339832668652995611/44331820982023163593750000000000000)⟩

theorem checked0 : input0.check 16 strip355Cell0 strip355Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (71/168), (89/210), (-1/2), (-1268909691/2500000000), (9883218329/5000000000), (-3687500000/25943448111), 2⟩],
   [⟨7, (71/168), (89/210), 0, (47145559/10000000000), (9883218329/5000000000), (9200000000000000000000/83019033972020754758493), 2⟩],
   (558530000000/1417505005117)⟩

theorem checked1 : input1.check 16 strip355Cell1 strip355Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (71/168), (89/210), 0, (47145559/10000000000), (9883218329/5000000000), (9200000000000000000000/83019033972020754758493), 2⟩],
   [⟨7, (71/168), (89/210), (1/2), (1004713287/2000000000), (9883218329/5000000000), (30200000000000000000000/83019033972020754758493), 3⟩],
   (3021434167068214317/4429703140990625000)⟩

theorem checked2 : input2.check 16 strip355Cell2 strip355Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip355Box0.domain 16)
  | 0 => some ⟨strip355Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip355Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip355Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip355Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip355

module

public import Step16.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip263

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨5, (263/840), (11/35), 0, (40224969/2500000000), (232115383/125000000), (-500000000/32496153613), 2⟩],
   [⟨5, (263/840), (11/35), (1/2), (649749081/1250000000), (232115383/125000000), (1650000000000000000000/6499230724001624807681), 3⟩],
   (138068616000000/140749886068243)⟩

theorem checked8 : input8.check 16 strip263Cell8 strip263Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (263/840), (11/35), (-1/2), (-1889828803/5000000000), (232115383/125000000), (1650000000000000000000/6499230724001624807681), 3⟩],
   [⟨6, (263/840), (11/35), 0, (28783609/156250000), (232115383/125000000), (3400000000000000000000/6499230724001624807681), 4⟩],
   (8464548729454604577/7037494303412150000)⟩

theorem checked9 : input9.check 16 strip263Cell9 strip263Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip263Box2.domain 16)
  | 8 => some ⟨strip263Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip263Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip263Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip263

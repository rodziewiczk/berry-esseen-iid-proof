module

public import Step16.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip271

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(57/64),
   [(-3/8), (4583/4096)],
   [⟨5, (271/840), (34/105), 0, (43067177/10000000000), (4679283237/2500000000), (-2375000000/24566236989), 2⟩],
   [⟨5, (271/840), (34/105), (1/2), (2545780117/5000000000), (4679283237/2500000000), (67000000000000000000000/393059791908098264947977), 2⟩],
   (22660360000000/34326044019867)⟩

theorem checked21 : input21.check 16 strip271Cell21 strip271Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨6, (271/840), (34/105), (-1/2), (-4168873989/10000000000), (4679283237/2500000000), (67000000000000000000000/393059791908098264947977), 2⟩],
   [⟨6, (271/840), (34/105), 0, (675472483/5000000000), (4679283237/2500000000), (172000000000000000000000/393059791908098264947977), 3⟩],
   (16044159488294270431/14302518341611250000)⟩

theorem checked22 : input22.check 16 strip271Cell22 strip271Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip271Box2.domain 16)
  | 21 => some ⟨strip271Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip271Cell22, input22.certify checked22⟩
  | _ => none

theorem covers2 : strip271Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip271

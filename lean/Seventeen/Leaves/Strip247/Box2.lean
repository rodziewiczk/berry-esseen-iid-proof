module

public import Seventeen.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip247

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (247/840), (31/105), 0, (247823091/10000000000), (3761506911/2000000000), (-1000000000000000000000/98739556398812181511659), 2⟩],
   [⟨5, (247/840), (31/105), (1/2), (2641831793/5000000000), (3761506911/2000000000), (50500000000000000000000/197479112840964867812361), 3⟩],
   (70542339000000/66734157781421)⟩

theorem checked5 : input5.check 17 strip247Cell5 strip247Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (247/840), (31/105), (-1/2), (-457182911/1250000000), (3761506911/2000000000), (50500000000000000000000/197479112840964867812361), 3⟩],
   [⟨6, (247/840), (31/105), 0, (1981252259/10000000000), (3761506911/2000000000), (103000000000000000000000/197479112840964867812361), 4⟩],
   (210402768428284866147/166835394453552500000)⟩

theorem checked6 : input6.check 17 strip247Cell6 strip247Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip247Box2.domain 17)
  | 5 => some ⟨strip247Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip247Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip247Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip247

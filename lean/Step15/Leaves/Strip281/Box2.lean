module

public import Step15.CountPlacement.Strip281

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip281

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨5, (281/840), (47/140), 0, (16511111/2000000000), (9144879799/5000000000), (-2500000000000000000000/128028317160337046316829), 2⟩],
   [⟨5, (281/840), (47/140), (1/2), (5121544841/10000000000), (9144879799/5000000000), (507812500000000000000/2000442456054390414213), 3⟩],
   (1413779062500/1544033320219)⟩

theorem checked11 : input11.check 15 strip281Cell11 strip281Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (281/840), (47/140), (-1/2), (-97173831/250000000), (9144879799/5000000000), (507812500000000000000/2000442456054390414213), 3⟩],
   [⟨6, (281/840), (47/140), 0, (858892747/5000000000), (9144879799/5000000000), (39062500000000000000/74090461335347793119), 4⟩],
   (342987441243388826031/308806664043800000000)⟩

theorem checked12 : input12.check 15 strip281Cell12 strip281Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip281Box2.domain 15)
  | 11 => some ⟨strip281Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip281Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip281Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip281

module

public import Eighteen.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip252

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (3/10), (253/840), (-1/2), (-4468741733/10000000000), (9732093709/5000000000), (1562500000000000000/38707190894954634899), 2⟩],
   [⟨6, (3/10), (253/840), 0, (90747247/1000000000), (9732093709/5000000000), (126562500000000000000/425779099844500983889), 3⟩],
   (4431166381199520283/3849363582960000000)⟩

theorem checked12 : input12.check 18 strip252Cell12 strip252Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip252Box2.domain 18)
  | 12 => some ⟨strip252Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip252Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip252

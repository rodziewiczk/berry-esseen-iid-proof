module

public import Seventeen.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip276

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input68 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (23/70), (277/840), (-1/2), (-4781693107/10000000000), (19383815017/10000000000), (-25000000000000000000/457370916059711158197), 2⟩],
   [⟨6, (23/70), (277/840), 0, (236837361/5000000000), (19383815017/10000000000), (41375000000000000000000/203530057689913437756399), 2⟩],
   (578477500000/725341390991)⟩

theorem checked68 : input68.check 17 strip276Cell68 strip276Box2.domain := by decide +kernel

def input69 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (23/70), (277/840), 0, (236837361/5000000000), (19383815017/10000000000), (41375000000000000000000/203530057689913437756399), 2⟩],
   [⟨6, (23/70), (277/840), (1/2), (5452133717/10000000000), (19383815017/10000000000), (93875000000000000000000/203530057689913437756399), 3⟩],
   (291800655010391591/259050496782500000)⟩

theorem checked69 : input69.check 17 strip276Cell69 strip276Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip276Box2.domain 17)
  | 68 => some ⟨strip276Cell68, input68.certify checked68⟩
  | 69 => some ⟨strip276Cell69, input69.certify checked69⟩
  | _ => none

theorem covers2 : strip276Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip276

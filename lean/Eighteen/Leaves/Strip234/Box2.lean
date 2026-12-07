module

public import Eighteen.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip234

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (39/140), (47/168), 0, (310175979/10000000000), (19044456583/10000000000), (-312500000000000000000/16663899507832041081939), 2⟩],
   [⟨5, (39/140), (47/168), (1/4), (2846574187/10000000000), (19044456583/10000000000), (37500000000000000000/333277990230965588039), 2⟩],
   (15207500000/29139246097)⟩

theorem checked32 : input32.check 18 strip234Cell32 strip234Box2.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (39/140), (47/168), (-3/4), (-6597585883/10000000000), (19044456583/10000000000), (37500000000000000000/333277990230965588039), 2⟩],
   [⟨6, (39/140), (47/168), (-1/2), (-902575409/2500000000), (19044456583/10000000000), (81250000000000000000/333277990230965588039), 3⟩],
   (94010000000/87417738291)⟩

theorem checked33 : input33.check 18 strip234Cell33 strip234Box2.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨6, (39/140), (47/168), (-1/2), (-902575409/2500000000), (19044456583/10000000000), (81250000000000000000/333277990230965588039), 3⟩],
   [⟨6, (39/140), (47/168), 0, (2025829183/10000000000), (19044456583/10000000000), (168750000000000000000/333277990230965588039), 3⟩],
   (626454773960070097/437088691455000000)⟩

theorem checked34 : input34.check 18 strip234Cell34 strip234Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip234Box2.domain 18)
  | 32 => some ⟨strip234Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip234Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip234Cell34, input34.certify checked34⟩
  | _ => none

theorem covers2 : strip234Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip234

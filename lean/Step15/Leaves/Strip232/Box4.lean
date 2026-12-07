module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (29/105), (233/840), (-3/4), (-6619237221/10000000000), (693583321/400000000), (97656250000000000000/1896516893472458081769), 2⟩],
   [⟨5, (29/105), (233/840), (-1/2), (-725004417/2000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   (7854328125/9854352337)⟩

theorem checked18 : input18.check 15 strip232Cell18 strip232Box4.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (29/105), (233/840), (-1/2), (-725004417/2000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   [⟨5, (29/105), (233/840), 0, (51194683/250000000), (693583321/400000000), (917968750000000000000/1896516893472458081769), 3⟩],
   (2562496791498783172719/1576696373920000000000)⟩

theorem checked19 : input19.check 15 strip232Cell19 strip232Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip232Box4.domain 15)
  | 18 => some ⟨strip232Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip232Cell19, input19.certify checked19⟩
  | _ => none

theorem covers4 : strip232Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip232

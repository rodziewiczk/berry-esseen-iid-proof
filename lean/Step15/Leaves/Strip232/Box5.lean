module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (29/105), (233/840), (-11/16), (-234646577/400000000), (693583321/400000000), (166015625000000000000/1896516893472458081769), 2⟩],
   [⟨5, (29/105), (233/840), (-5/8), (-5115463763/10000000000), (693583321/400000000), (78125000000000000000/632172297824152693923), 2⟩],
   (20421253125/39417409348)⟩

theorem checked20 : input20.check 15 strip232Cell20 strip232Box5.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (29/105), (233/840), (-5/8), (-5115463763/10000000000), (693583321/400000000), (78125000000000000000/632172297824152693923), 2⟩],
   [⟨5, (29/105), (233/840), (-1/2), (-725004417/2000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   (7854328125/9854352337)⟩

theorem checked21 : input21.check 15 strip232Cell21 strip232Box5.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(41/64),
   [(7/4)],
   [⟨5, (29/105), (233/840), (-1/2), (-725004417/2000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   [⟨5, (29/105), (233/840), 0, (51194683/250000000), (693583321/400000000), (917968750000000000000/1896516893472458081769), 3⟩],
   (2569749841449550008207/1576696373920000000000)⟩

theorem checked22 : input22.check 15 strip232Cell22 strip232Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip232Box5.domain 15)
  | 20 => some ⟨strip232Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip232Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip232Cell22, input22.certify checked22⟩
  | _ => none

theorem covers5 : strip232Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip232

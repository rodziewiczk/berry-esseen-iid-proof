module

public import Step16.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip232

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (29/105), (233/840), (-1/2), (-844875317/2000000000), (17908244343/10000000000), (6500000000000000000000/188036565612047009141403), 2⟩],
   [⟨5, (29/105), (233/840), (-1/4), (-1464499759/10000000000), (17908244343/10000000000), (32750000000000000000000/188036565612047009141403), 2⟩],
   (14556688125/19708704674)⟩

theorem checked47 : input47.check 16 strip232Cell47 strip232Box3.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (29/105), (233/840), (-1/4), (-1464499759/10000000000), (17908244343/10000000000), (32750000000000000000000/188036565612047009141403), 2⟩],
   [⟨5, (29/105), (233/840), 0, (612509391/5000000000), (17908244343/10000000000), (59000000000000000000000/188036565612047009141403), 3⟩],
   (12776373750/9854352337)⟩

theorem checked48 : input48.check 16 strip232Cell48 strip232Box3.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (29/105), (233/840), 0, (612509391/5000000000), (17908244343/10000000000), (59000000000000000000000/188036565612047009141403), 3⟩],
   [⟨5, (29/105), (233/840), (1/2), (3103516289/5000000000), (17908244343/10000000000), (111500000000000000000000/188036565612047009141403), 4⟩],
   (76086915213377149263/49271761685000000000)⟩

theorem checked49 : input49.check 16 strip232Cell49 strip232Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip232Box3.domain 16)
  | 47 => some ⟨strip232Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip232Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip232Cell49, input49.certify checked49⟩
  | _ => none

theorem covers3 : strip232Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip232

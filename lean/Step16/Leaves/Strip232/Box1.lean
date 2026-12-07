module

public import Step16.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip232

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (29/105), (233/840), 0, (61704311/2500000000), (17908244343/10000000000), (-4600000000/18803656557), 2⟩],
   [⟨4, (29/105), (233/840), (1/4), (687395667/2500000000), (17908244343/10000000000), (-1975000000/18803656557), 2⟩],
   (-320824996935998568674125320458808135903/931447516860373562020000000000000000000)⟩

theorem checked7 : input7.check 16 strip232Cell7 strip232Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (29/105), (233/840), (1/4), (687395667/2500000000), (17908244343/10000000000), (-1975000000/18803656557), 2⟩],
   [⟨4, (29/105), (233/840), (1/2), (661156891/1250000000), (17908244343/10000000000), (6500000000000000000000/188036565612047009141403), 2⟩],
   (1780314375/9854352337)⟩

theorem checked8 : input8.check 16 strip232Cell8 strip232Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (29/105), (233/840), (-1/2), (-844875317/2000000000), (17908244343/10000000000), (6500000000000000000000/188036565612047009141403), 2⟩],
   [⟨5, (29/105), (233/840), 0, (612509391/5000000000), (17908244343/10000000000), (59000000000000000000000/188036565612047009141403), 3⟩],
   (34296034472059319883/98543523370000000000)⟩

theorem checked9 : input9.check 16 strip232Cell9 strip232Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip232Box1.domain 16)
  | 7 => some ⟨strip232Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip232Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip232Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip232Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip232

module

public import Step15.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip224

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (4/15), (15/56), (-13/16), (-3757049809/5000000000), (4287806409/2500000000), (-58125000000000000000000/120058579451492372301233), 3⟩],
   [⟨4, (4/15), (15/56), (-3/4), (-216914167/312500000), (4287806409/2500000000), (-53750000000000000000000/120058579451492372301233), 3⟩],
   (-11523482872378737533409477453273275373/8338325785818124976000000000000000000)⟩

theorem checked8 : input8.check 15 strip224Cell8 strip224Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (4/15), (15/56), (-3/4), (-216914167/312500000), (4287806409/2500000000), (-53750000000000000000000/120058579451492372301233), 3⟩],
   [⟨4, (4/15), (15/56), (-1/2), (-912424521/2000000000), (4287806409/2500000000), (-36250000000000000000000/120058579451492372301233), 2⟩],
   (-483545278417968750/521145361613632811)⟩

theorem checked9 : input9.check 15 strip224Cell9 strip224Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨4, (4/15), (15/56), (-1/2), (-912424521/2000000000), (4287806409/2500000000), (-36250000000000000000000/120058579451492372301233), 2⟩],
   [⟨4, (4/15), (15/56), (-1/4), (-1038069797/5000000000), (4287806409/2500000000), (-18750000000000000000000/120058579451492372301233), 2⟩],
   (-1876085490598847140641537/2668264251461799992320000)⟩

theorem checked10 : input10.check 15 strip224Cell10 strip224Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip224Box1.domain 15)
  | 8 => some ⟨strip224Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip224Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip224Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip224Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip224

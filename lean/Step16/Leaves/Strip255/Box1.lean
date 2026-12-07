module

public import Step16.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip255

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (17/56), (608360481442647/2000000000000000), (-3/4), (-3582800219/5000000000), (18402374711/10000000000), (-77110481442647/230029683850000), 3⟩],
   [⟨5, (17/56), (608360481442647/2000000000000000), (-1/2), (-936582173/2000000000), (18402374711/10000000000), (-45860481442647/230029683850000), 2⟩],
   (-9001206084242806812660370188912317600000/13766807216738956760369373691595196817909)⟩

theorem checked6 : input6.check 16 strip255Cell6 strip255Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (17/56), (32/105), (-1/2), (-23914379/50000000), (4603065133/2500000000), (-4937500000/24166091943), 2⟩],
   [⟨5, (17/56), (32/105), (-3/8), (-3514933253/10000000000), (4603065133/2500000000), (-3296875000/24166091943), 2⟩],
   (-2126534937402363109491012457130535033/5011291691998155080468750000000000000)⟩

theorem checked7 : input7.check 16 strip255Cell7 strip255Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (17/56), (32/105), (-3/8), (-3514933253/10000000000), (4603065133/2500000000), (-3296875000/24166091943), 2⟩],
   [⟨5, (17/56), (32/105), (-1/4), (-89407887/400000000), (4603065133/2500000000), (-1656250000/24166091943), 2⟩],
   (-16507914292275000000/83387893754849300539)⟩

theorem checked8 : input8.check 16 strip255Cell8 strip255Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (17/56), (32/105), (-1/4), (-89407887/400000000), (4603065133/2500000000), (-1656250000/24166091943), 2⟩],
   [⟨5, (17/56), (32/105), 0, (336011377/10000000000), (4603065133/2500000000), (26000000000000000000000/386657471172096664367793), 2⟩],
   (893648000000/3048472386921)⟩

theorem checked9 : input9.check 16 strip255Cell9 strip255Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (17/56), (32/105), 0, (336011377/10000000000), (4603065133/2500000000), (26000000000000000000000/386657471172096664367793), 2⟩],
   [⟨5, (17/56), (32/105), (1/8), (1614956371/10000000000), (4603065133/2500000000), (52250000000000000000000/386657471172096664367793), 2⟩],
   (11163755790940909289/31754920697093750000)⟩

theorem checked10 : input10.check 16 strip255Cell10 strip255Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip255Box1.domain 16)
  | 6 => some ⟨strip255Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip255Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip255Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip255Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip255Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip255Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip255

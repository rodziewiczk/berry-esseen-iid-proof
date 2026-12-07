module

public import Seventeen.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip239

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(51/64),
   [(7/4)],
   [⟨5, (239/840), (96869030607501/340000000000000), (-1/2), (-4537892529/10000000000), (2326313143/1250000000), (-3434515303750500000000/18610505142587205001649), 2⟩],
   [⟨5, (239/840), (96869030607501/340000000000000), 0, (602213527/10000000000), (2326313143/1250000000), (391371174062375000000/4652626286678706084441), 2⟩],
   (4591116600000/12961619522413)⟩

theorem checked9 : input9.check 17 strip239Cell9 strip239Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (239/840), (2/7), 0, (447198577/10000000000), (18626292587/10000000000), (1000000000000000000000/13038404811773677906689), 2⟩],
   [⟨5, (239/840), (2/7), (1/2), (5472656237/10000000000), (18626292587/10000000000), (500000000000000000000/1448711645752630878521), 3⟩],
   (441107778644016684543/324040488060325000000)⟩

theorem checked10 : input10.check 17 strip239Cell10 strip239Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip239Box2.domain 17)
  | 9 => some ⟨strip239Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip239Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip239Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip239

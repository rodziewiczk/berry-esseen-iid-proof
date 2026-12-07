module

public import Eighteen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip229

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (229/840), (23/84), 0, (216800137/5000000000), (1182403807/625000000), (62500000000000000000/1655365330111143312123), 2⟩],
   [⟨5, (229/840), (23/84), (1/2), (5465366843/10000000000), (1182403807/625000000), (500000000000000000000/1655365330111143312123), 3⟩],
   (17384246250000/12980592472367)⟩

theorem checked8 : input8.check 18 strip229Cell8 strip229Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (229/840), (23/84), (-1/2), (-816601861/2500000000), (1182403807/625000000), (500000000000000000000/1655365330111143312123), 3⟩],
   [⟨6, (229/840), (23/84), 0, (122203141/500000000), (1182403807/625000000), (312500000000000000000/551788443370381104041), 4⟩],
   (14930783976215049789/11047312742440000000)⟩

theorem checked9 : input9.check 18 strip229Cell9 strip229Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip229Box2.domain 18)
  | 8 => some ⟨strip229Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip229Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip229Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip229

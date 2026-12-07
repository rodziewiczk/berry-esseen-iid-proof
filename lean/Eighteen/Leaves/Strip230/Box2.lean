module

public import Eighteen.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip230

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/84), (11/40), 0, (203273987/5000000000), (18943996411/10000000000), (250000000000000000/9471998205507451779), 2⟩],
   [⟨5, (23/84), (11/40), (1/2), (5439214799/10000000000), (18943996411/10000000000), (250000000000000000/861090745955222889), 3⟩],
   (2010708000/1564037743)⟩

theorem checked8 : input8.check 18 strip230Cell8 strip230Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (23/84), (11/40), (-1/2), (-417443361/1250000000), (18943996411/10000000000), (250000000000000000/861090745955222889), 3⟩],
   [⟨6, (23/84), (11/40), 0, (1178014951/5000000000), (18943996411/10000000000), (1750000000000000000/3157332735169150593), 4⟩],
   (209624095299123915921/156403774300000000000)⟩

theorem checked9 : input9.check 18 strip230Cell9 strip230Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip230Box2.domain 18)
  | 8 => some ⟨strip230Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip230Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip230Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip230

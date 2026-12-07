module

public import Eighteen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip228

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (19/70), (229/840), 0, (115469417/2500000000), (9446377937/5000000000), (16250000000000000000/330623227824571585519), 2⟩],
   [⟨5, (19/70), (229/840), (1/2), (5492753699/10000000000), (9446377937/5000000000), (103750000000000000000/330623227824571585519), 3⟩],
   (235066800784801130719/172364417819040000000)⟩

theorem checked8 : input8.check 18 strip228Cell8 strip228Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (4898761542966611/18000000000000000), (229/840), (-1/2), (-3058849357/10000000000), (9446377937/5000000000), (103750000000000000000/330623227824571585519), 3⟩],
   [⟨6, (4898761542966611/18000000000000000), (229/840), 0, (1326646197/5000000000), (9446377937/5000000000), (191250000000000000000/330623227824571585519), 4⟩],
   (6938925241825397809125000000000000000000/5100790007589744108588722649407106464969)⟩

theorem checked9 : input9.check 18 strip228Cell9 strip228Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip228Box2.domain 18)
  | 8 => some ⟨strip228Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip228Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip228Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip228

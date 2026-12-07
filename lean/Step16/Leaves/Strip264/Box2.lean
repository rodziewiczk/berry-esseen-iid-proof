module

public import Step16.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip264

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨5, (11/35), (53/168), 0, (143140277/10000000000), (18588209757/10000000000), (-2500000000/97588101219), 2⟩],
   [⟨5, (11/35), (53/168), (1/2), (5181570017/10000000000), (18588209757/10000000000), (2375000000000000000000/9758810124002439702531), 3⟩],
   (4363515625/4642307659)⟩

theorem checked8 : input8.check 16 strip264Cell8 strip264Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (11/35), (53/168), (-1/2), (-3833503451/10000000000), (18588209757/10000000000), (2375000000000000000000/9758810124002439702531), 3⟩],
   [⟨6, (11/35), (53/168), 0, (1775450153/10000000000), (18588209757/10000000000), (5000000000000000000000/9758810124002439702531), 4⟩],
   (182517416644534097/153196152747000000)⟩

theorem checked9 : input9.check 16 strip264Cell9 strip264Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip264Box2.domain 16)
  | 8 => some ⟨strip264Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip264Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip264Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip264

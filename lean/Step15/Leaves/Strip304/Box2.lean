module

public import Step15.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip304

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (38/105), (61/168), (-1/2), (-4708035453/10000000000), (9312432943/5000000000), (19531250000000000000/679031568837477603867), 2⟩],
   [⟨6, (38/105), (61/168), 0, (633439657/10000000000), (9312432943/5000000000), (605468750000000000000/2037094706512432811601), 3⟩],
   (2098073250193205551/2289560731008000000)⟩

theorem checked8 : input8.check 15 strip304Cell8 strip304Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip304Box2.domain 15)
  | 8 => some ⟨strip304Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip304Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip304

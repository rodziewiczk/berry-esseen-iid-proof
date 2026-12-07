module

public import Step16.CountPlacement.Strip267

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip267

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨5, (89/280), (67/210), 0, (95135413/10000000000), (18644301471/10000000000), (-5500000000/97882582707), 2⟩],
   [⟨5, (89/280), (67/210), (1/2), (5137718233/10000000000), (18644301471/10000000000), (10375000000000000000000/48941291364012235322841), 3⟩],
   (32394740000000/39577379362907)⟩

theorem checked13 : input13.check 16 strip267Cell13 strip267Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (89/280), (67/210), (-1/2), (-79717567/200000000), (18644301471/10000000000), (10375000000000000000000/48941291364012235322841), 3⟩],
   [⟨6, (89/280), (67/210), 0, (1584675559/10000000000), (18644301471/10000000000), (23500000000000000000000/48941291364012235322841), 4⟩],
   (5737545812400570063/4947172420363375000)⟩

theorem checked14 : input14.check 16 strip267Cell14 strip267Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip267Box2.domain 16)
  | 13 => some ⟨strip267Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip267Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip267Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip267

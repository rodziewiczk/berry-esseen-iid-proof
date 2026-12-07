module

public import Step15.CountPlacement.Strip356

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip356

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨7, (89/210), (17/40), (-1/2), (-4766936231/10000000000), (19145821999/10000000000), (1220703125000000000/18697091798024687403), 2⟩],
   [⟨7, (89/210), (17/40), 0, (135113867/2500000000), (19145821999/10000000000), (6103515625000000000/18697091798024687403), 3⟩],
   (338495375619809512713/532161890871160000000)⟩

theorem checked3 : input3.check 15 strip356Cell3 strip356Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip356Box1.domain 15)
  | 3 => some ⟨strip356Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip356Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip356

module

public import Eighteen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip244

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(29/32),
   [(-3/8), (285/256)],
   [⟨5, (61/210), (7/24), 0, (3670477/250000000), (2410507597/1250000000), (-1250000000000000000000/9642030386922346413483), 2⟩],
   [⟨5, (61/210), (7/24), (1/2), (2593601471/5000000000), (2410507597/1250000000), (6250000000000000000/48210151945229697027), 2⟩],
   (23877157500000/41262435677543)⟩

theorem checked8 : input8.check 18 strip244Cell8 strip244Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (61/210), (7/24), (-1/2), (-2076065933/5000000000), (2410507597/1250000000), (6250000000000000000/48210151945229697027), 2⟩],
   [⟨6, (61/210), (7/24), 0, (1337538157/10000000000), (2410507597/1250000000), (6250000000000000000/16070050648409899009), 3⟩],
   (106460084857714353801/82524871355086000000)⟩

theorem checked9 : input9.check 18 strip244Cell9 strip244Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip244Box2.domain 18)
  | 8 => some ⟨strip244Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip244Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip244Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip244

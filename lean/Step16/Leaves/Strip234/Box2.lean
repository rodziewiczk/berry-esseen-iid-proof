module

public import Step16.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip234

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   [⟨4, (39/140), (47/168), (1/4), (548165349/2000000000), (17955285859/10000000000), (-1484375000/11783156343), 2⟩],
   (-240198520503084533598869196354349083/574327151349298389250000000000000000)⟩

theorem checked5 : input5.check 16 strip234Cell5 strip234Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨4, (39/140), (47/168), (1/4), (548165349/2000000000), (17955285859/10000000000), (-1484375000/11783156343), 2⟩],
   [⟨4, (39/140), (47/168), (1/2), (5284613829/10000000000), (17955285859/10000000000), (1000000000000000000000/75412200612018853050153), 2⟩],
   (2765000000/29139246097)⟩

theorem checked6 : input6.check 16 strip234Cell6 strip234Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (39/140), (47/168), (-1/2), (-859517101/2000000000), (17955285859/10000000000), (1000000000000000000000/75412200612018853050153), 2⟩],
   [⟨5, (39/140), (47/168), 0, (560544727/5000000000), (17955285859/10000000000), (22000000000000000000000/75412200612018853050153), 3⟩],
   (10091744243491757/29139246097000000)⟩

theorem checked7 : input7.check 16 strip234Cell7 strip234Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip234Box2.domain 16)
  | 5 => some ⟨strip234Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip234Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip234Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip234Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip234

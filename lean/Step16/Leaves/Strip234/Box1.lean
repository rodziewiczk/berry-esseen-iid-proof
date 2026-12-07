module

public import Step16.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip234

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(15/16),
   [(3/2)],
   [⟨4, (39/140), (47/168), (-1/2), (-222884479/500000000), (17955285859/10000000000), (-6406250000/11783156343), 3⟩],
   [⟨4, (39/140), (47/168), (-1/4), (-54348733/250000000), (17955285859/10000000000), (-4765625000/11783156343), 3⟩],
   (-10702877683879650015963456170244614433/8365582352428925790400000000000000000)⟩

theorem checked2 : input2.check 16 strip234Cell2 strip234Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), (-1/4), (-54348733/250000000), (17955285859/10000000000), (-4765625000/11783156343), 3⟩],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   (-48470206001000000000/57513378672948864809)⟩

theorem checked3 : input3.check 16 strip234Cell3 strip234Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (39/140), (47/168), 0, (24119789/1000000000), (17955285859/10000000000), (-3125000000/11783156343), 2⟩],
   [⟨4, (39/140), (47/168), (1/8), (1482506783/10000000000), (17955285859/10000000000), (-2304687500/11783156343), 2⟩],
   (-105574351975716057302463/151350996507760170550000)⟩

theorem checked4 : input4.check 16 strip234Cell4 strip234Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip234Box1.domain 16)
  | 2 => some ⟨strip234Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip234Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip234Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip234Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip234

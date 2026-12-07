module

public import Step15.CountPlacement.Strip341

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip341

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (341/840), (13/32), 0, 0, (9510736121/5000000000), (-468750000000000000000/9510736120532584353949), 2⟩, ⟨6, (13/32), (683/1680), 0, 0, (19023668909/10000000000), (-6875000000000000000000/133165682356983642488759), 2⟩, ⟨6, (683/1680), (1367/3360), 0, 0, (19025858339/10000000000), (-7187500000000000000000/133181008356269985596051), 2⟩, ⟨6, (1367/3360), (57/140), 0, 0, (9514020267/5000000000), (-7500000000000000000000/133196283712426093700611), 2⟩],
   [⟨6, (341/840), (57/140), (1/2), (2468356277/5000000000), (9514020267/5000000000), (42968750000000000000/208119193343080262901), 3⟩],
   (36129909375000/52225561527557)⟩

theorem checked3 : input3.check 15 strip341Cell3 strip341Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨7, (341/840), (57/140), (-1/2), (-547656527/1250000000), (9514020267/5000000000), (42968750000000000000/208119193343080262901), 3⟩],
   [⟨7, (341/840), (57/140), 0, (530465857/5000000000), (9514020267/5000000000), (97656250000000000000/208119193343080262901), 4⟩],
   (1476191387440407128589/2089022461102280000000)⟩

theorem checked4 : input4.check 15 strip341Cell4 strip341Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip341Box1.domain 15)
  | 3 => some ⟨strip341Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip341Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip341Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip341

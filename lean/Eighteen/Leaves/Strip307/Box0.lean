module

public import Eighteen.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip307

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (307/840), (11/30), (-1/2), (-4849255707/10000000000), (20445048301/10000000000), (-5500000000000000000000/10222524149563384836831), 3⟩],
   [⟨6, (307/840), (41/112), 0, 0, (20438044133/10000000000), (-34375000000000000000/119221924103926503363), 2⟩, ⟨6, (41/112), (11/30), 0, 0, (20445048301/10000000000), (-1000000000000000000000/3407508049854461612277), 2⟩],
   (-9007633333660291739186715599819411187/9581379075163236000625000000000000000)⟩

theorem checked0 : input0.check 18 strip307Cell0 strip307Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [(-1/4), (10753/8192)],
   [⟨6, (307/840), (41/112), 0, 0, (20438044133/10000000000), (-34375000000000000000/119221924103926503363), 2⟩, ⟨6, (41/112), (11/30), 0, 0, (20445048301/10000000000), (-1000000000000000000000/3407508049854461612277), 2⟩],
   [⟨6, (307/840), (11/30), (1/2), (998730061/2000000000), (20445048301/10000000000), (-500000000000000000000/10222524149563384836831), 2⟩],
   (-25766412581250000000/199292684763395308813)⟩

theorem checked1 : input1.check 18 strip307Cell1 strip307Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (307/840), (11/30), (-1/2), (-77228771/156250000), (20445048301/10000000000), (-500000000000000000000/10222524149563384836831), 2⟩],
   [⟨7, (307/840), (11/30), 0, (4264967/156250000), (20445048301/10000000000), (50000000000000000000/255563103792177866311), 2⟩],
   (296579430000000/393993534453259)⟩

theorem checked2 : input2.check 18 strip307Cell2 strip307Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (307/840), (11/30), 0, (4264967/156250000), (20445048301/10000000000), (50000000000000000000/255563103792177866311), 2⟩],
   [⟨7, (307/840), (11/30), (1/2), (209445879/400000000), (20445048301/10000000000), (112500000000000000000/255563103792177866311), 3⟩],
   (223491114022039125129/246245959033286875000)⟩

theorem checked3 : input3.check 18 strip307Cell3 strip307Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip307Box0.domain 18)
  | 0 => some ⟨strip307Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip307Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip307Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip307Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip307Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip307

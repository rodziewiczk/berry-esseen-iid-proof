module

public import Eighteen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip231

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (11/40), (29/105), (-1/2), (-186955173/400000000), (3793872611/2000000000), (-44000000000000000000/177047388500385253557), 2⟩],
   [⟨5, (11/40), (29/105), (-3/8), (-856864997/2500000000), (3793872611/2000000000), (-97000000000000000000/531142165501155760671), 2⟩],
   (-350054799320410565459874974976108129/541718536136660210195312500000000000)⟩

theorem checked3 : input3.check 18 strip231Cell3 strip231Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨5, (11/40), (463/1680), (-3/8), (-1656150307/5000000000), (18956700797/10000000000), (-23500000000000000000000/132696905564308842953091), 2⟩],
   [⟨5, (11/40), (463/1680), (-5/16), (-2682113249/10000000000), (18956700797/10000000000), (-2125000000000000000000/14744100618256538105899), 2⟩],
   (-58003282890000000000/110735964512076423377)⟩

theorem checked4 : input4.check 18 strip231Cell4 strip231Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨5, (463/1680), (29/105), (-3/8), (-3320234131/10000000000), (3793872611/2000000000), (-97000000000000000000/531142165501155760671), 2⟩],
   [⟨5, (463/1680), (29/105), (-5/16), (-538224201/2000000000), (3793872611/2000000000), (-26500000000000000000/177047388500385253557), 2⟩],
   (-13316127546030750000000/24495964711761058531829)⟩

theorem checked5 : input5.check 18 strip231Cell5 strip231Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (11/40), (29/105), (-5/16), (-2798263061/10000000000), (3793872611/2000000000), (-26500000000000000000/177047388500385253557), 2⟩],
   [⟨5, (11/40), (29/105), (-1/4), (-2165955833/10000000000), (3793872611/2000000000), (-62000000000000000000/531142165501155760671), 2⟩],
   (-5549213012625000000/13867994525098501381)⟩

theorem checked6 : input6.check 18 strip231Cell6 strip231Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (11/40), (29/105), (-1/4), (-2165955833/10000000000), (3793872611/2000000000), (-62000000000000000000/531142165501155760671), 2⟩],
   [⟨5, (11/40), (29/105), 0, (38070187/1000000000), (3793872611/2000000000), (25000000000000000000/1659819267562734035373), 2⟩],
   (79790000000/712190272453)⟩

theorem checked7 : input7.check 18 strip231Cell7 strip231Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (11/40), (29/105), 0, (38070187/1000000000), (3793872611/2000000000), (25000000000000000000/1659819267562734035373), 2⟩],
   [⟨5, (11/40), (29/105), (1/8), (1654643907/10000000000), (3793872611/2000000000), (134375000000000000000/1659819267562734035373), 2⟩],
   (589688321826167347/1780475681132500000)⟩

theorem checked8 : input8.check 18 strip231Cell8 strip231Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip231Box1.domain 18)
  | 3 => some ⟨strip231Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip231Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip231Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip231Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip231Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip231Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip231Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip231

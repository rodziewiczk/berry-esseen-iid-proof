module

public import Step16.CountPlacement.Strip378

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip378

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (9/20), (379/840), (-1/2), (-317918039/625000000), (199044771/100000000), (-18875000000/52249252377), 3⟩],
   [⟨7, (9/20), (1513/3360), 0, 0, (995047081/500000000), (-2687500000/26119985871), 2⟩, ⟨7, (1513/3360), (757/1680), 0, 0, (2487765913/1250000000), (-40000000/379949703), 2⟩, ⟨7, (757/1680), (101/224), 0, 0, (19903305797/10000000000), (-3750000000/34830785143), 2⟩, ⟨7, (101/224), (379/840), 0, 0, (199044771/100000000), (-5750000000/52249252377), 2⟩],
   (-210128390592130888941310548460492053/672462390815418651250000000000000000)⟩

theorem checked0 : input0.check 16 strip378Cell0 strip378Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (9/20), (1513/3360), 0, 0, (995047081/500000000), (-2687500000/26119985871), 2⟩, ⟨7, (1513/3360), (757/1680), 0, 0, (2487765913/1250000000), (-40000000/379949703), 2⟩, ⟨7, (757/1680), (101/224), 0, 0, (19903305797/10000000000), (-3750000000/34830785143), 2⟩, ⟨7, (101/224), (379/840), 0, 0, (199044771/100000000), (-5750000000/52249252377), 2⟩],
   [⟨7, (9/20), (379/840), (1/2), (4933601609/10000000000), (199044771/100000000), (2360000000000000000000/16719760764004179940191), 2⟩],
   (15958000000/32834585421)⟩

theorem checked1 : input1.check 16 strip378Cell1 strip378Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (9/20), (379/840), (-1/2), (-2320018879/5000000000), (199044771/100000000), (2360000000000000000000/16719760764004179940191), 2⟩],
   [⟨8, (9/20), (379/840), 0, (681370123/10000000000), (199044771/100000000), (6560000000000000000000/16719760764004179940191), 3⟩],
   (25786751396223539/45603590862500000)⟩

theorem checked2 : input2.check 16 strip378Cell2 strip378Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip378Box0.domain 16)
  | 0 => some ⟨strip378Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip378Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip378Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip378Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip378

module

public import Eighteen.CountPlacement.Strip319

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip319

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (319/840), (8/21), 0, (3520499/1250000000), (10301575073/5000000000), (-1000000000000000000000/2403700850029723194783), 3⟩],
   [⟨6, (319/840), (8/21), (1/2), (5152954273/10000000000), (10301575073/5000000000), (-1250000000000000000000/7211102550089169584349), 2⟩],
   (-311583321915887272314960605852274648951/576928376723962313847500000000000000000)⟩

theorem checked0 : input0.check 18 strip319Cell0 strip319Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (319/840), (8/21), (-1/2), (-2545346887/5000000000), (10301575073/5000000000), (-1250000000000000000000/7211102550089169584349), 2⟩],
   [⟨7, (319/840), (8/21), 0, (31533/625000000), (10301575073/5000000000), (125000000000000000000/1802775637893948374503), 2⟩],
   (231231420000000/806609482804213)⟩

theorem checked1 : input1.check 18 strip319Cell1 strip319Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (319/840), (8/21), 0, (31533/625000000), (10301575073/5000000000), (125000000000000000000/1802775637893948374503), 2⟩],
   [⟨7, (319/840), (8/21), (1/2), (5003281139/10000000000), (10301575073/5000000000), (562500000000000000000/1802775637893948374503), 3⟩],
   (5817445768393740369/6953530024174250000)⟩

theorem checked2 : input2.check 18 strip319Cell2 strip319Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip319Box0.domain 18)
  | 0 => some ⟨strip319Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip319Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip319Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip319Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip319

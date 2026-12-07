module

public import Step15.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip318

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (53/140), (319/840), (1/4), (501526727/2000000000), (2349581747/1250000000), (-31250000000000000000000/131576577816674645659963), 2⟩],
   [⟨5, (53/140), (319/840), (1/2), (639150173/1250000000), (2349581747/1250000000), (-13750000000000000000000/131576577816674645659963), 2⟩],
   (-25235126113135126601504937175749657/86744914211899353092800000000000000)⟩

theorem checked1 : input1.check 15 strip318Cell1 strip318Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (53/140), (319/840), (-1/2), (-992795803/2000000000), (2349581747/1250000000), (-13750000000000000000000/131576577816674645659963), 2⟩],
   [⟨6, (53/140), (319/840), 0, (57507829/2500000000), (2349581747/1250000000), (166015625000000000000/1027942014404839859451), 2⟩],
   (2613900351446068727/7454926961840000000)⟩

theorem checked2 : input2.check 15 strip318Cell2 strip318Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip318Box1.domain 15)
  | 1 => some ⟨strip318Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip318Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip318Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip318

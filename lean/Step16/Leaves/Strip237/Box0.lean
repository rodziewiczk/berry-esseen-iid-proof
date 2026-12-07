module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), (-1/2), (-2212148473/5000000000), (18024674447/10000000000), (-7750000000/13518505833), 3⟩],
   [⟨4, (79/280), (17/60), 0, (239449191/10000000000), (18024674447/10000000000), (-4000000000/13518505833), 2⟩],
   (-387444775784030213836737559578725439/411010209450859476500000000000000000)⟩

theorem checked0 : input0.check 16 strip237Cell0 strip237Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), 0, (239449191/10000000000), (18024674447/10000000000), (-4000000000/13518505833), 2⟩],
   [⟨4, (79/280), (17/60), (1/8), (1477250233/10000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   (-618924284368750000/822020418901718953)⟩

theorem checked1 : input1.check 16 strip237Cell1 strip237Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), (1/8), (1477250233/10000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   [⟨4, (79/280), (17/60), (3/16), (1051927849/5000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   (-10707608038647266455304739/15031230517060003712000000)⟩

theorem checked2 : input2.check 16 strip237Cell2 strip237Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip237Box0.domain 16)
  | 0 => some ⟨strip237Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip237Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip237Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip237Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip237

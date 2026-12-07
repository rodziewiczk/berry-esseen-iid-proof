module

public import Seventeen.CountPlacement.Strip266

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip266

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (19/60), (89/280), (-1/2), (-954618829/2000000000), (4799744559/2500000000), (-2875000000000000000000/6108765801671007801697), 3⟩],
   [⟨5, (19/60), (89/280), 0, (25725267/10000000000), (4799744559/2500000000), (-14125000000000000000000/67196423818381085818667), 2⟩],
   (-16387982410898031325597857054175203151/24682418147991138943750000000000000000)⟩

theorem checked0 : input0.check 17 strip266Cell0 strip266Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (19/60), (89/280), 0, (25725267/10000000000), (4799744559/2500000000), (-14125000000000000000000/67196423818381085818667), 2⟩],
   [⟨5, (19/60), (89/280), (1/4), (2540775747/10000000000), (4799744559/2500000000), (-5375000000000000000000/67196423818381085818667), 2⟩],
   (-31654662991489485868041/49364836295982277887500)⟩

theorem checked1 : input1.check 17 strip266Cell1 strip266Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip266Box0.domain 17)
  | 0 => some ⟨strip266Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip266Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip266Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip266

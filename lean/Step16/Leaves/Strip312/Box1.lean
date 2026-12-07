module

public import Step16.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip312

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (13/35), (125/336), 0, 0, (19333787821/10000000000), (2500000000000000000000/101502386076025375596519), 2⟩, ⟨6, (125/336), (313/840), 0, 0, (3868015247/2000000000), (8000000000000000000000/406141600956101535400239), 2⟩],
   [⟨6, (13/35), (313/840), (1/2), (2507886921/5000000000), (3868015247/2000000000), (113000000000000000000000/406141600956101535400239), 3⟩],
   (7596649850594940247/8504085932320000000)⟩

theorem checked4 : input4.check 16 strip312Cell4 strip312Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip312Box1.domain 16)
  | 4 => some ⟨strip312Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip312Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip312

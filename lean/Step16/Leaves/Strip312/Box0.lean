module

public import Step16.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip312

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (13/35), (313/840), 0, (26134231/1250000000), (3868015247/2000000000), (-25250000000/50767700109), 3⟩],
   [⟨5, (13/35), (313/840), (1/4), (2720520193/10000000000), (3868015247/2000000000), (-18687500000/50767700109), 3⟩],
   (-1132525573195929699235192702620437349/1044074652094350110000000000000000000)⟩

theorem checked0 : input0.check 16 strip312Cell0 strip312Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (13/35), (313/840), (1/4), (2720520193/10000000000), (3868015247/2000000000), (-18687500000/50767700109), 3⟩],
   [⟨5, (13/35), (313/840), (1/2), (1338545313/2500000000), (3868015247/2000000000), (-12125000000/50767700109), 2⟩],
   (-798903958986328125/1148482117303785121)⟩

theorem checked1 : input1.check 16 strip312Cell1 strip312Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (13/35), (313/840), (-1/2), (-1011535769/2000000000), (3868015247/2000000000), (-12125000000/50767700109), 2⟩],
   [⟨6, (13/35), (125/336), 0, 0, (19333787821/10000000000), (2500000000000000000000/101502386076025375596519), 2⟩, ⟨6, (125/336), (313/840), 0, 0, (3868015247/2000000000), (8000000000000000000000/406141600956101535400239), 2⟩],
   (69816250000/690956982001)⟩

theorem checked2 : input2.check 16 strip312Cell2 strip312Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨6, (13/35), (125/336), 0, 0, (19333787821/10000000000), (2500000000000000000000/101502386076025375596519), 2⟩, ⟨6, (125/336), (313/840), 0, 0, (3868015247/2000000000), (8000000000000000000000/406141600956101535400239), 2⟩],
   [⟨6, (13/35), (313/840), (1/2), (2507886921/5000000000), (3868015247/2000000000), (113000000000000000000000/406141600956101535400239), 3⟩],
   (277728161342797361/850408593232000000)⟩

theorem checked3 : input3.check 16 strip312Cell3 strip312Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip312Box0.domain 16)
  | 0 => some ⟨strip312Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip312Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip312Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip312Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip312Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip312

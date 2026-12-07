module

public import Step15.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip277

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨4, (277/840), (19812350452819/60000000000000), (1/8), (27255793/156250000), (4553535133/2500000000), (-4140438066023750000000/9107070263944079260217), 3⟩],
   [⟨4, (277/840), (19812350452819/60000000000000), (3/16), (1186467221/5000000000), (4553535133/2500000000), (-3827938066023750000000/9107070263944079260217), 3⟩],
   (-1355853641229168584922101613817734468750000/1102701094174627682031222274454158928697277)⟩

theorem checked0 : input0.check 15 strip277Cell0 strip277Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (277/840), (139/420), (-13/16), (-7916934857/10000000000), (4556138399/2500000000), (-3398437500000000000000/7973242197190406150581), 3⟩],
   [⟨5, (277/840), (139/420), (-3/4), (-7329543903/10000000000), (4556138399/2500000000), (-3125000000000000000000/7973242197190406150581), 3⟩],
   (-33178536161843184195740839491069267/29453328469911915080000000000000000)⟩

theorem checked1 : input1.check 15 strip277Cell1 strip277Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (277/840), (139/420), (-3/4), (-7329543903/10000000000), (4556138399/2500000000), (-3125000000000000000000/7973242197190406150581), 3⟩],
   [⟨5, (277/840), (139/420), (-1/2), (-1226660217/2500000000), (4556138399/2500000000), (-2031250000000000000000/7973242197190406150581), 2⟩],
   (-538385736937500000/736333211747797877)⟩

theorem checked2 : input2.check 15 strip277Cell2 strip277Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (277/840), (139/420), (-1/2), (-1226660217/2500000000), (4556138399/2500000000), (-2031250000000000000000/7973242197190406150581), 2⟩],
   [⟨5, (277/840), (139/420), 0, (75963091/5000000000), (4556138399/2500000000), (15625000000000000000/797324219888689504683), 2⟩],
   (-229592207782753402409361/368166605873898938500000)⟩

theorem checked3 : input3.check 15 strip277Cell3 strip277Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip277Box0.domain 15)
  | 0 => some ⟨strip277Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip277Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip277Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip277Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip277Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip277

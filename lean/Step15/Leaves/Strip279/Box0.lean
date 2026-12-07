module

public import Step15.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip279

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (93/280), (1/3), (-13/16), (-7903545947/10000000000), (2282177323/1250000000), (-8125000000000000000000/18257418579977929979849), 3⟩],
   [⟨5, (93/280), (1/3), (-3/4), (-3661018187/5000000000), (2282177323/1250000000), (-7500000000000000000000/18257418579977929979849), 3⟩],
   (-380928667946164305668979849185787/322035610284671335937500000000000)⟩

theorem checked0 : input0.check 15 strip279Cell0 strip279Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (93/280), (1/3), (-3/4), (-3661018187/5000000000), (2282177323/1250000000), (-7500000000000000000000/18257418579977929979849), 3⟩],
   [⟨5, (93/280), (1/3), (-1/2), (-983923603/2000000000), (2282177323/1250000000), (-5000000000000000000000/18257418579977929979849), 2⟩],
   (-14437225634765625/18478181224610107)⟩

theorem checked1 : input1.check 15 strip279Cell1 strip279Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (93/280), (1/3), (-1/2), (-983923603/2000000000), (2282177323/1250000000), (-5000000000000000000000/18257418579977929979849), 2⟩],
   [⟨5, (93/280), (1/3), 0, (115654123/10000000000), (2282177323/1250000000), 0, 2⟩],
   (-463328189847171287/747308994004976000)⟩

theorem checked2 : input2.check 15 strip279Cell2 strip279Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip279Box0.domain 15)
  | 0 => some ⟨strip279Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip279Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip279Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip279Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip279

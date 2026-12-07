module

public import Step16.CountPlacement.Strip385

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip385

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (11/24), (193/420), (-1/2), (-2516660341/5000000000), (19934359403/10000000000), (-895000000/2093107737), 3⟩],
   [⟨7, (11/24), (1541/3360), 0, 0, (9965713259/5000000000), (-17750000000/104639989209), 2⟩, ⟨7, (1541/3360), (257/560), 0, 0, (3986482261/2000000000), (-3000000000/17440859891), 2⟩, ⟨7, (257/560), (1543/3360), 0, 0, (19933388933/10000000000), (-18250000000/104650291893), 2⟩, ⟨7, (1543/3360), (193/420), 0, 0, (19934359403/10000000000), (-370000000/2093107737), 2⟩],
   (-328903500876470802340916320889045991/630537027384821735750000000000000000)⟩

theorem checked0 : input0.check 16 strip385Cell0 strip385Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (11/24), (1541/3360), 0, 0, (9965713259/5000000000), (-17750000000/104639989209), 2⟩, ⟨7, (1541/3360), (257/560), 0, 0, (3986482261/2000000000), (-3000000000/17440859891), 2⟩, ⟨7, (257/560), (1543/3360), 0, 0, (19933388933/10000000000), (-18250000000/104650291893), 2⟩, ⟨7, (1543/3360), (193/420), 0, 0, (19934359403/10000000000), (-370000000/2093107737), 2⟩],
   [⟨7, (11/24), (193/420), (1/2), (994269473/2000000000), (19934359403/10000000000), (31000000000000000000000/418621547484104655386871), 2⟩],
   (95748000000/356256517903)⟩

theorem checked1 : input1.check 16 strip385Cell1 strip385Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨8, (11/24), (193/420), (-1/2), (-2388787243/5000000000), (19934359403/10000000000), (31000000000000000000000/418621547484104655386871), 2⟩],
   [⟨8, (11/24), (193/420), 0, (489047123/10000000000), (19934359403/10000000000), (136000000000000000000000/418621547484104655386871), 3⟩],
   (1565402864495229/2944268743000000)⟩

theorem checked2 : input2.check 16 strip385Cell2 strip385Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip385Box0.domain 16)
  | 0 => some ⟨strip385Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip385Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip385Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip385Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip385

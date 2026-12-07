module

public import Step16.CountPlacement.Strip342

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip342

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (57/140), (49/120), (-1/2), (-986748437/2000000000), (9830508069/5000000000), (-3875000000/7372881051), 3⟩],
   [⟨6, (57/140), (1369/3360), 0, 0, (19654322051/10000000000), (-851562500/3224537211), 2⟩, ⟨6, (1369/3360), (137/336), 0, 0, (19656560877/10000000000), (-27500000000/103196944599), 2⟩, ⟨6, (137/336), (457/1120), 0, 0, (9829396119/5000000000), (-9250000000/34402886413), 2⟩, ⟨6, (457/1120), (49/120), 0, 0, (9830508069/5000000000), (-2000000000/7372881051), 2⟩],
   (-4060555730160363686157489487373271093/5049965870493219412187500000000000000)⟩

theorem checked0 : input0.check 16 strip342Cell0 strip342Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (57/140), (1369/3360), 0, 0, (19654322051/10000000000), (-851562500/3224537211), 2⟩, ⟨6, (1369/3360), (137/336), 0, 0, (19656560877/10000000000), (-27500000000/103196944599), 2⟩, ⟨6, (137/336), (457/1120), 0, 0, (9829396119/5000000000), (-9250000000/34402886413), 2⟩, ⟨6, (457/1120), (49/120), 0, 0, (9830508069/5000000000), (-2000000000/7372881051), 2⟩],
   [⟨6, (57/140), (49/120), (1/2), (1243976549/2500000000), (9830508069/5000000000), (-125000000/7372881051), 2⟩],
   (-1090728556000000000/48479672356734906357)⟩

theorem checked1 : input1.check 16 strip342Cell1 strip342Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨7, (57/140), (49/120), (-1/2), (-616008443/1250000000), (9830508069/5000000000), (-125000000/7372881051), 2⟩],
   [⟨7, (57/140), (49/120), 0, (77639517/2500000000), (9830508069/5000000000), (2800000000000000000000/11796609684002949152421), 3⟩],
   (14609543961176499713/19369577167007500000)⟩

theorem checked2 : input2.check 16 strip342Cell2 strip342Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip342Box0.domain 16)
  | 0 => some ⟨strip342Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip342Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip342Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip342Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip342

module

public import Step16.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip245

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (41/140), (-1/2), (-860609261/2000000000), (9101468821/5000000000), (-2075000000/3185514087), 4⟩],
   [⟨4, (7/24), (41/140), 0, (272823117/10000000000), (9101468821/5000000000), (-400000000/1061838029), 3⟩],
   (-157303903954225709756058246318874777/131750082229039481835937500000000000)⟩

theorem checked0 : input0.check 16 strip245Cell0 strip245Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (41/140), 0, (272823117/10000000000), (9101468821/5000000000), (-400000000/1061838029), 3⟩],
   [⟨4, (7/24), (41/140), (1/8), (1502183223/10000000000), (9101468821/5000000000), (-981250000/3185514087), 2⟩],
   (-4681669943600000000/4721922947088775029)⟩

theorem checked1 : input1.check 16 strip245Cell1 strip245Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (41/140), (1/8), (1502183223/10000000000), (9101468821/5000000000), (-981250000/3185514087), 2⟩],
   [⟨4, (7/24), (41/140), (3/16), (132940571/625000000), (9101468821/5000000000), (-290625000/1061838029), 2⟩],
   (-4246552443706250000/4721922947088775029)⟩

theorem checked2 : input2.check 16 strip245Cell2 strip245Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (7/24), (41/140), (-13/16), (-156952577/200000000), (9101468821/5000000000), (-290625000/1061838029), 2⟩],
   [⟨5, (7/24), (41/140), (-3/4), (-7209354539/10000000000), (9101468821/5000000000), (-762500000/3185514087), 2⟩],
   (-3731466797468750000/4721922947088775029)⟩

theorem checked3 : input3.check 16 strip245Cell3 strip245Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (7/24), (41/140), (-3/4), (-7209354539/10000000000), (9101468821/5000000000), (-762500000/3185514087), 2⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-922175033/2000000000), (9101468821/5000000000), (-325000000/3185514087), 2⟩],
   (-188989893619663501999199/281066842088617561250000)⟩

theorem checked4 : input4.check 16 strip245Cell4 strip245Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip245Box0.domain 16)
  | 0 => some ⟨strip245Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip245Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip245Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip245Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip245Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip245Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip245

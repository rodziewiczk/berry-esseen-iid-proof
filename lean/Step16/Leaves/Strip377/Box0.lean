module

public import Step16.CountPlacement.Strip377

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip377

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (377/840), (9/20), (-1/2), (-5092146611/10000000000), (19899748743/10000000000), (-350000000/994987437), 3⟩],
   [⟨7, (377/840), (503/1120), 0, 0, (621753967/312500000), (-650000000/6963644429), 2⟩, ⟨7, (503/1120), (151/336), 0, 0, (9948670703/5000000000), (-10000000000/104461042371), 2⟩, ⟨7, (151/336), (1511/3360), 0, 0, (310914823/156250000), (-10250000000/104467380507), 2⟩, ⟨7, (1511/3360), (9/20), 0, 0, (19899748743/10000000000), (-100000000/994987437), 2⟩],
   (-17439545499816849680149460676244363/61697877530889068218750000000000000)⟩

theorem checked0 : input0.check 16 strip377Cell0 strip377Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (377/840), (503/1120), 0, 0, (621753967/312500000), (-650000000/6963644429), 2⟩, ⟨7, (503/1120), (151/336), 0, 0, (9948670703/5000000000), (-10000000000/104461042371), 2⟩, ⟨7, (151/336), (1511/3360), 0, 0, (310914823/156250000), (-10250000000/104467380507), 2⟩, ⟨7, (1511/3360), (9/20), 0, 0, (19899748743/10000000000), (-100000000/994987437), 2⟩],
   [⟨7, (377/840), (9/20), (1/2), (2465346379/5000000000), (19899748743/10000000000), (1500000000000000000000/9949874372002487468593), 2⟩],
   (5613226500000/10852111286029)⟩

theorem checked1 : input1.check 16 strip377Cell1 strip377Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (377/840), (9/20), (-1/2), (-2308681701/5000000000), (19899748743/10000000000), (1500000000000000000000/9949874372002487468593), 2⟩],
   [⟨8, (377/840), (9/20), 0, (712003987/10000000000), (19899748743/10000000000), (4000000000000000000000/9949874372002487468593), 3⟩],
   (9523055611116018279/16695555824660000000)⟩

theorem checked2 : input2.check 16 strip377Cell2 strip377Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip377Box0.domain 16)
  | 0 => some ⟨strip377Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip377Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip377Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip377Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip377

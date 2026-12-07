module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (23/84), (11/40), (-3/4), (-216084627/312500000), (8646711803/5000000000), (-4375000000000000000000/8646711801069263179109), 3⟩],
   [⟨4, (23/84), (11/40), (-1/2), (-1151142561/2500000000), (8646711803/5000000000), (-3125000000000000000000/8646711801069263179109), 3⟩],
   (-818061707255963273422679354529850929/749209568849727059375000000000000000)⟩

theorem checked0 : input0.check 15 strip230Cell0 strip230Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (23/84), (11/40), (-1/2), (-1151142561/2500000000), (8646711803/5000000000), (-3125000000000000000000/8646711801069263179109), 3⟩],
   [⟨4, (23/84), (11/40), (-3/8), (-425046141/1250000000), (8646711803/5000000000), (-2500000000000000000000/8646711801069263179109), 2⟩],
   (-217048549218750000/239747062031912659)⟩

theorem checked1 : input1.check 15 strip230Cell1 strip230Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (23/84), (11/40), (-3/8), (-425046141/1250000000), (8646711803/5000000000), (-2500000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), (-5/16), (-1394184503/5000000000), (8646711803/5000000000), (-2187500000000000000000/8646711801069263179109), 2⟩],
   (-193678216875000000/239747062031912659)⟩

theorem checked2 : input2.check 15 strip230Cell2 strip230Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), (-5/16), (-1394184503/5000000000), (8646711803/5000000000), (-2187500000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), (-1/4), (-33917941/156250000), (8646711803/5000000000), (-1875000000000000000000/8646711801069263179109), 2⟩],
   (-19189957351947955317/27399664232218589600)⟩

theorem checked3 : input3.check 15 strip230Cell3 strip230Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (1027530828341/3750000000000), (11/40), (-1/4), (-1070313557/5000000000), (8646711803/5000000000), (-1875000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (1027530828341/3750000000000), (11/40), 0, (370344827/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   (-14716067650395409176346669453463632015539/20828368532814291395800469392704667125305)⟩

theorem checked4 : input4.check 15 strip230Cell4 strip230Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip230Box0.domain 15)
  | 0 => some ⟨strip230Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip230Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip230Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip230Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip230Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip230Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip230

module

public import Step16.CountPlacement.Strip404

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip404

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (101/210), (27/56), 0, (23743017/10000000000), (19987240829/10000000000), (-12500000000/34977671449), 3⟩],
   [⟨7, (101/210), (27/56), (1/2), (5227709347/10000000000), (19987240829/10000000000), (-3750000000/34977671449), 2⟩],
   (-3809985158590220119585306732411166837/12380610872370678925000000000000000000)⟩

theorem checked0 : input0.check 16 strip404Cell0 strip404Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨8, (101/210), (27/56), (-1/2), (-4985079703/10000000000), (19987240829/10000000000), (-3750000000/34977671449), 2⟩],
   [⟨8, (101/210), (27/56), 0, (2836981/200000000), (19987240829/10000000000), (625000000000000000000/4372208932001093052233), 2⟩],
   (2398274465706617589/5446043914760000000)⟩

theorem checked1 : input1.check 16 strip404Cell1 strip404Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip404Box0.domain 16)
  | 0 => some ⟨strip404Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip404Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip404Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip404

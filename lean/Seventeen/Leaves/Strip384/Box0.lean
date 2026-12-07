module

public import Seventeen.CountPlacement.Strip384

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip384

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (16/35), (769/1680), 0, 0, (20541754633/10000000000), (-12625000000000000000000/33182834405432519896011), 2⟩, ⟨7, (769/1680), (11/24), 0, 0, (20543821727/10000000000), (-625000000000000000000/1621880662269322167009), 2⟩],
   [⟨7, (16/35), (11/24), (1/2), (259168227/500000000), (20543821727/10000000000), (-4375000000000000000000/30815732583117121173171), 2⟩],
   (-237218845405458638741579037984159/557008677660360100000000000000000)⟩

theorem checked0 : input0.check 17 strip384Cell0 strip384Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (16/35), (11/24), (-1/2), (-5075803687/10000000000), (20543821727/10000000000), (-4375000000000000000000/30815732583117121173171), 2⟩],
   [⟨8, (16/35), (11/24), 0, (1266309/500000000), (20543821727/10000000000), (3125000000000000000000/30815732589309253524561), 2⟩],
   (4363515625/11831297131)⟩

theorem checked1 : input1.check 17 strip384Cell1 strip384Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (16/35), (11/24), 0, (1266309/500000000), (20543821727/10000000000), (3125000000000000000000/30815732589309253524561), 2⟩],
   [⟨8, (16/35), (11/24), (1/2), (1249378453/2500000000), (20543821727/10000000000), (10625000000000000000000/30815732589309253524561), 3⟩],
   (399209370780578379/757203016384000000)⟩

theorem checked2 : input2.check 17 strip384Cell2 strip384Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip384Box0.domain 17)
  | 0 => some ⟨strip384Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip384Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip384Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip384Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip384

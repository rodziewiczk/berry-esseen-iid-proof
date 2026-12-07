module

public import Step15.CountPlacement.Strip384

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip384

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (16/35), (11/24), 0, (22681747/2000000000), (3859512059/2000000000), (-4375000000000000000000/9648780145566538060447), 3⟩],
   [⟨6, (16/35), (11/24), (1/2), (668116173/1250000000), (3859512059/2000000000), (-1875000000000000000000/9648780145566538060447), 2⟩],
   (-93611928884406804321572168337566367/168183377371984172800000000000000000)⟩

theorem checked0 : input0.check 15 strip384Cell0 strip384Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (16/35), (11/24), (-1/2), (-5063363833/10000000000), (3859512059/2000000000), (-1875000000000000000000/9648780145566538060447), 2⟩],
   [⟨7, (16/35), (11/24), 0, (1660101/1000000000), (3859512059/2000000000), (39062500000000000000/603048759219095064867), 2⟩],
   (21817578125/94650377048)⟩

theorem checked1 : input1.check 15 strip384Cell1 strip384Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (16/35), (11/24), 0, (1660101/1000000000), (3859512059/2000000000), (39062500000000000000/603048759219095064867), 2⟩],
   [⟨7, (16/35), (11/24), (1/2), (2504644791/5000000000), (3859512059/2000000000), (195312500000000000000/603048759219095064867), 3⟩],
   (133136889106803945909/242304965242880000000)⟩

theorem checked2 : input2.check 15 strip384Cell2 strip384Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip384Box0.domain 15)
  | 0 => some ⟨strip384Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip384Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip384Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip384Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip384

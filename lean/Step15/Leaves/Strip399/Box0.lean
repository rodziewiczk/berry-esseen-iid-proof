module

public import Step15.CountPlacement.Strip399

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip399

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (19/40), (10/21), (-1/2), (-1008776811/2000000000), (19342948583/10000000000), (-5625000000000000000000/16925080008201614613469), 2⟩],
   [⟨7, (19/40), (799/1680), 0, 0, (9670917891/5000000000), (-2343750000000000000000/33848212614536039461819), 2⟩, ⟨7, (799/1680), (10/21), 0, 0, (19342948583/10000000000), (-1250000000000000000000/16925080008201614613469), 2⟩],
   (-16077076527652802694028371252358131/81976339308206961921875000000000000)⟩

theorem checked0 : input0.check 15 strip399Cell0 strip399Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (19/40), (799/1680), 0, 0, (9670917891/5000000000), (-2343750000000000000000/33848212614536039461819), 2⟩, ⟨7, (799/1680), (10/21), 0, 0, (19342948583/10000000000), (-1250000000000000000000/16925080008201614613469), 2⟩],
   [⟨7, (19/40), (10/21), (1/2), (4999389603/10000000000), (19342948583/10000000000), (781250000000000000000/4231270002898711269567), 3⟩],
   (2359994429187746299/4981261722780000000)⟩

theorem checked1 : input1.check 15 strip399Cell1 strip399Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip399Box0.domain 15)
  | 0 => some ⟨strip399Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip399Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip399Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip399

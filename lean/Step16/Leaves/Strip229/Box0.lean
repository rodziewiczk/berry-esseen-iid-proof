module

public import Step16.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip229

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨4, (229/840), (23/84), (-1/2), (-4498173707/10000000000), (17836496001/10000000000), (-11562500/23410401), 3⟩],
   [⟨4, (229/840), (23/84), (-3/8), (-670929281/2000000000), (17836496001/10000000000), (-9921875/23410401), 3⟩],
   (-26115367247867792999392895260344355987707/19551336790804569465813800000000000000000)⟩

theorem checked0 : input0.check 16 strip229Cell0 strip229Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [(5/4)],
   [⟨4, (229/840), (23/84), (-3/8), (-670929281/2000000000), (17836496001/10000000000), (-9921875/23410401), 3⟩],
   [⟨4, (229/840), (23/84), (-5/16), (-2769664181/10000000000), (17836496001/10000000000), (-18203125/46820802), 3⟩],
   (-120850191216605812500000/97756683954022847329069)⟩

theorem checked1 : input1.check 16 strip229Cell1 strip229Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (229/840), (23/84), (-5/16), (-2769664181/10000000000), (17836496001/10000000000), (-18203125/46820802), 3⟩],
   [⟨4, (229/840), (23/84), (-1/4), (-2176658953/10000000000), (17836496001/10000000000), (-8281250/23410401), 2⟩],
   (-111370759033082062500000/97756683954022847329069)⟩

theorem checked2 : input2.check 16 strip229Cell2 strip229Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (229/840), (23/84), (-1/4), (-2176658953/10000000000), (17836496001/10000000000), (-8281250/23410401), 2⟩],
   [⟨4, (229/840), (23/84), 0, (262078541/10000000000), (17836496001/10000000000), (-5000000/23410401), 2⟩],
   (-66798780570648000000000/97756683954022847329069)⟩

theorem checked3 : input3.check 16 strip229Cell3 strip229Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (229/840), (23/84), 0, (262078541/10000000000), (17836496001/10000000000), (-5000000/23410401), 2⟩],
   [⟨4, (229/840), (23/84), (1/16), (220977567/2500000000), (17836496001/10000000000), (-8359375/46820802), 2⟩],
   (-215060159527377161969148408/305489637356321397903340625)⟩

theorem checked4 : input4.check 16 strip229Cell4 strip229Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip229Box0.domain 16)
  | 0 => some ⟨strip229Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip229Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip229Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip229Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip229Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip229Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip229

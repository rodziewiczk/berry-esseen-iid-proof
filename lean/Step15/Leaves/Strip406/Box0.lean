module

public import Step15.CountPlacement.Strip406

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip406

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (29/60), (407/840), (-1/2), (-156169151/312500000), (19355638231/10000000000), (-53750000000000000000000/135489467600938326654149), 3⟩],
   [⟨7, (29/60), (271/560), 0, 0, (9677455293/5000000000), (-2265625000000000000000/16935546761186672415797), 2⟩, ⟨7, (271/560), (407/840), 0, 0, (19355638231/10000000000), (-18750000000000000000000/135489467600938326654149), 2⟩],
   (-3125168453880456019518286922992119/7937768258773133884000000000000000)⟩

theorem checked0 : input0.check 15 strip406Cell0 strip406Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (29/60), (271/560), 0, 0, (9677455293/5000000000), (-2265625000000000000000/16935546761186672415797), 2⟩, ⟨7, (271/560), (407/840), 0, 0, (19355638231/10000000000), (-18750000000000000000000/135489467600938326654149), 2⟩],
   [⟨7, (29/60), (407/840), (1/2), (2518991423/5000000000), (19355638231/10000000000), (253906250000000000000/2117022931688815520433), 2⟩],
   (35905500000/89850041671)⟩

theorem checked1 : input1.check 15 strip406Cell1 strip406Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (29/60), (407/840), (-1/2), (-4614570061/10000000000), (19355638231/10000000000), (253906250000000000000/2117022931688815520433), 2⟩],
   [⟨8, (29/60), (407/840), 0, (673242523/10000000000), (19355638231/10000000000), (800781250000000000000/2117022931688815520433), 3⟩],
   (394578635697706527/898500416710000000)⟩

theorem checked2 : input2.check 15 strip406Cell2 strip406Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip406Box0.domain 15)
  | 0 => some ⟨strip406Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip406Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip406Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip406Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip406

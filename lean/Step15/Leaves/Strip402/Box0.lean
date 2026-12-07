module

public import Step15.CountPlacement.Strip402

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip402

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (67/140), (403/840), (-1/2), (-5026959729/10000000000), (3869809449/2000000000), (-12187500000000000000000/33860832676547888124421), 3⟩],
   [⟨7, (67/140), (23/48), 0, 0, (9674049803/5000000000), (-468750000000000000000/4837024900544125107013), 2⟩, ⟨7, (23/48), (403/840), 0, 0, (3869809449/2000000000), (-312500000000000000000/3078257516049808011311), 2⟩],
   (-23680208261172075089516840234347137/84389161913079439427500000000000000)⟩

theorem checked0 : input0.check 15 strip402Cell0 strip402Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (67/140), (23/48), 0, 0, (9674049803/5000000000), (-468750000000000000000/4837024900544125107013), 2⟩, ⟨7, (23/48), (403/840), 0, 0, (3869809449/2000000000), (-312500000000000000000/3078257516049808011311), 2⟩],
   [⟨7, (67/140), (403/840), (1/2), (1253122611/2500000000), (3869809449/2000000000), (664062500000000000000/4232604085416793976211), 2⟩],
   (2534567877912581/5522724005500000)⟩

theorem checked1 : input1.check 15 strip402Cell1 strip402Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip402Box0.domain 15)
  | 0 => some ⟨strip402Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip402Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip402Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip402

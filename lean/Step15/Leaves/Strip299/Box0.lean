module

public import Step15.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip299

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (299/840), (5/14), (-1/2), (-4912791301/10000000000), (2319710903/1250000000), (-60000000000000000000000/129903810554108590083413), 3⟩],
   [⟨5, (299/840), (599/1680), 0, 0, (18550798409/10000000000), (-24375000000000000000000/129855588859537436122297), 2⟩, ⟨5, (599/1680), (5/14), 0, 0, (2319710903/1250000000), (-25000000000000000000000/129903810554108590083413), 2⟩],
   (-306183691508803793706408547722247339500244662255817/526768438528885552187500000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip299Cell0 strip299Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip299Box0.domain 15)
  | 0 => some ⟨strip299Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip299Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip299

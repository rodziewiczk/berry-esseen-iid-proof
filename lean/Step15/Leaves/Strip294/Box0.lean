module

public import Step15.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip294

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/20), (59/168), (-1/2), (-4937954669/10000000000), (3697477997/2000000000), (-3359375000000000000000/8088233117674498777877), 3⟩],
   [⟨5, (7/20), (589/1680), 0, 0, (18480187383/10000000000), (-2265625000000000000000/16170163958055732330867), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (3697477997/2000000000), (-1171875000000000000000/8088233117674498777877), 2⟩],
   (-155443078256628821115591807251308173346760844903/264478246033600946875000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip294Cell0 strip294Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip294Box0.domain 15)
  | 0 => some ⟨strip294Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip294Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip294

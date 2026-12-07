module

public import Step15.CountPlacement.Strip335

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip335

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (67/168), (671/1680), 0, 0, (18968945599/10000000000), (9765625000000000000/2074728425172171163101), 2⟩, ⟨6, (671/1680), (2/5), 0, 0, (9486832981/5000000000), 0, 2⟩],
   [⟨6, (67/168), (2/5), (1/2), (310740361/625000000), (9486832981/5000000000), (78125000000000000000/296463530667072310767), 3⟩],
   (7566231549052767717/10252118818343750000)⟩

theorem checked4 : input4.check 15 strip335Cell4 strip335Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip335Box2.domain 15)
  | 4 => some ⟨strip335Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip335Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip335

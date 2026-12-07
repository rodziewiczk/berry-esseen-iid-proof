module

public import Step15.CountPlacement.Strip335

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip335

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (67/168), (2/5), (-1/2), (-2544563003/5000000000), (9486832981/5000000000), (-1000000000000000000000/3794733191762949112679), 2⟩],
   [⟨6, (67/168), (671/1680), 0, 0, (18968945599/10000000000), (9765625000000000000/2074728425172171163101), 2⟩, ⟨6, (671/1680), (2/5), 0, 0, (9486832981/5000000000), 0, 2⟩],
   (9954000000/328067802187)⟩

theorem checked2 : input2.check 15 strip335Cell2 strip335Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (67/168), (671/1680), 0, 0, (18968945599/10000000000), (9765625000000000000/2074728425172171163101), 2⟩, ⟨6, (671/1680), (2/5), 0, 0, (9486832981/5000000000), 0, 2⟩],
   [⟨6, (67/168), (2/5), (1/2), (310740361/625000000), (9486832981/5000000000), (78125000000000000000/296463530667072310767), 3⟩],
   (1413402695185696551/4100847527337500000)⟩

theorem checked3 : input3.check 15 strip335Cell3 strip335Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip335Box1.domain 15)
  | 2 => some ⟨strip335Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip335Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip335Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip335

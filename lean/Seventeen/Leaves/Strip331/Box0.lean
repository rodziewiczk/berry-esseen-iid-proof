module

public import Seventeen.CountPlacement.Strip331

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip331

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (331/840), (221/560), 0, 0, (10076330969/5000000000), (-49625000000000000000000/141068633557932265529421), 2⟩, ⟨6, (221/560), (83/210), 0, 0, (20157936493/10000000000), (-75500000000000000000000/211658333143024243212891), 2⟩],
   [⟨6, (331/840), (83/210), (1/2), (15814541/31250000), (20157936493/10000000000), (-23000000000000000000000/211658333143024243212891), 2⟩],
   (-9559865342702985315037056857454322701231/30378942246434434965255800000000000000000)⟩

theorem checked0 : input0.check 17 strip331Cell0 strip331Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (331/840), (83/210), (-1/2), (-5047759663/10000000000), (20157936493/10000000000), (-23000000000000000000000/211658333143024243212891), 2⟩],
   [⟨7, (331/840), (83/210), 0, (106389771/10000000000), (20157936493/10000000000), (29500000000000000000000/211658333186368186968003), 2⟩],
   (12112122000000/23521842284537)⟩

theorem checked1 : input1.check 17 strip331Cell1 strip331Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (331/840), (83/210), 0, (106389771/10000000000), (20157936493/10000000000), (29500000000000000000000/211658333186368186968003), 2⟩],
   [⟨7, (331/840), (83/210), (1/2), (203168491/400000000), (20157936493/10000000000), (82000000000000000000000/211658333186368186968003), 3⟩],
   (116548610719255095213/147011514278356250000)⟩

theorem checked2 : input2.check 17 strip331Cell2 strip331Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip331Box0.domain 17)
  | 0 => some ⟨strip331Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip331Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip331Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip331Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip331

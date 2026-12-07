module

public import Seventeen.CountPlacement.Strip340

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip340

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (17/42), (341/840), 0, (57142317/10000000000), (316368083/156250000), (-11828125000000000000000/26574918971319869322711), 3⟩],
   [⟨6, (17/42), (341/840), (1/2), (2608764141/5000000000), (316368083/156250000), (-5265625000000000000000/26574918971319869322711), 2⟩],
   (-363120810580180422532451704500696884337/604285382785463491308593750000000000000)⟩

theorem checked0 : input0.check 17 strip340Cell0 strip340Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (17/42), (341/840), (-1/2), (-5117286367/10000000000), (316368083/156250000), (-5265625000000000000000/26574918971319869322711), 2⟩],
   [⟨7, (17/42), (227/560), 0, 0, (10121420853/5000000000), (1906250000000000000000/35424972987838849440179), 2⟩, ⟨7, (227/560), (341/840), 0, 0, (316368083/156250000), (10375000000000000000000/212599351813903126567341), 2⟩],
   (2792650000/13907300721)⟩

theorem checked1 : input1.check 17 strip340Cell1 strip340Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (17/42), (227/560), 0, 0, (10121420853/5000000000), (1906250000000000000000/35424972987838849440179), 2⟩, ⟨7, (227/560), (341/840), 0, 0, (316368083/156250000), (10375000000000000000000/212599351813903126567341), 2⟩],
   [⟨7, (17/42), (341/840), (1/2), (1239979771/2500000000), (316368083/156250000), (62875000000000000000000/212599351813903126567341), 3⟩],
   (172183311984945465981/231788345350000000000)⟩

theorem checked2 : input2.check 17 strip340Cell2 strip340Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip340Box0.domain 17)
  | 0 => some ⟨strip340Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip340Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip340Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip340Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip340

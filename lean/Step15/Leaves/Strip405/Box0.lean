module

public import Step15.CountPlacement.Strip405

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip405

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (27/56), (29/60), (-1/2), (-5005547293/10000000000), (9677077727/5000000000), (-150000000000000000000/387083109063167930803), 3⟩],
   [⟨7, (27/56), (811/1680), 0, 0, (604792901/312500000), (-2812500000000000000000/22578934970278938765787), 2⟩, ⟨7, (811/1680), (29/60), 0, 0, (9677077727/5000000000), (-50000000000000000000/387083109063167930803), 2⟩],
   (-2610839282641417610501787167037880929/7145522513312730312500000000000000000)⟩

theorem checked0 : input0.check 15 strip405Cell0 strip405Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (27/56), (811/1680), 0, 0, (604792901/312500000), (-2812500000000000000000/22578934970278938765787), 2⟩, ⟨7, (811/1680), (29/60), 0, 0, (9677077727/5000000000), (-50000000000000000000/387083109063167930803), 2⟩],
   [⟨7, (27/56), (29/60), (1/2), (5030751073/10000000000), (9677077727/5000000000), (78125000000000000000/604817358032386784619), 2⟩],
   (558530000000/1304167464027)⟩

theorem checked1 : input1.check 15 strip405Cell1 strip405Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (27/56), (29/60), (-1/2), (-45966007/100000000), (9677077727/5000000000), (78125000000000000000/604817358032386784619), 2⟩],
   [⟨8, (27/56), (29/60), 0, (698271813/10000000000), (9677077727/5000000000), (78125000000000000000/201605786010795594873), 3⟩],
   (18100597226342677627/40755233250843750000)⟩

theorem checked2 : input2.check 15 strip405Cell2 strip405Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip405Box0.domain 15)
  | 0 => some ⟨strip405Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip405Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip405Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip405Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip405

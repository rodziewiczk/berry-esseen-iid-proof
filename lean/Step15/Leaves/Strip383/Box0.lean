module

public import Step15.CountPlacement.Strip383

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip383

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (383/840), (16/35), 0, (5978071/625000000), (9646824581/5000000000), (-7500000000000000000000/16881943014038295359201), 3⟩],
   [⟨6, (383/840), (16/35), (1/2), (5322199941/10000000000), (9646824581/5000000000), (-3125000000000000000000/16881943014038295359201), 2⟩],
   (-177213392450581559800161954797497017987/335378002029820798826500000000000000000)⟩

theorem checked0 : input0.check 15 strip383Cell0 strip383Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (383/840), (16/35), (-1/2), (-5060714357/10000000000), (9646824581/5000000000), (-3125000000000000000000/16881943014038295359201), 2⟩],
   [⟨7, (383/840), (16/35), 0, (6694851/2500000000), (9646824581/5000000000), (312500000000000000000/4220485754357878671519), 2⟩],
   (113102325000000/435876223359371)⟩

theorem checked1 : input1.check 15 strip383Cell1 strip383Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (383/840), (16/35), 0, (6694851/2500000000), (9646824581/5000000000), (312500000000000000000/4220485754357878671519), 2⟩],
   [⟨7, (383/840), (16/35), (1/2), (1002900407/2000000000), (9646824581/5000000000), (156250000000000000000/468942861595319852391), 3⟩],
   (60689044314119225277/108969055839842750000)⟩

theorem checked2 : input2.check 15 strip383Cell2 strip383Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip383Box0.domain 15)
  | 0 => some ⟨strip383Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip383Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip383Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip383Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip383

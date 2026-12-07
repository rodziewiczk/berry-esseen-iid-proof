module

public import Eighteen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip243

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [(5/4)],
   [⟨5, (81/280), (61/210), (-3/4), (-878450757/1250000000), (4815207627/2500000000), (-68500000000000000000000/134825813531326000315071), 3⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-947051401/2000000000), (4815207627/2500000000), (-1000000000000000000000/2643643402575019614021), 3⟩],
   (-5155776307716229420266480315583707/4158559798469898275000000000000000)⟩

theorem checked0 : input0.check 18 strip243Cell0 strip243Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨5, (81/280), (61/210), (-1/2), (-947051401/2000000000), (4815207627/2500000000), (-1000000000000000000000/2643643402575019614021), 3⟩],
   [⟨5, (81/280), (61/210), (-3/8), (-3543722257/10000000000), (4815207627/2500000000), (-42250000000000000000000/134825813531326000315071), 2⟩],
   (-14189616770875000000/13473733747042470411)⟩

theorem checked1 : input1.check 18 strip243Cell1 strip243Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (81/280), (61/210), (-3/8), (-3543722257/10000000000), (4815207627/2500000000), (-42250000000000000000000/134825813531326000315071), 2⟩],
   [⟨5, (81/280), (61/210), (-1/4), (-1163857879/5000000000), (4815207627/2500000000), (-33500000000000000000000/134825813531326000315071), 2⟩],
   (-102715374356000000000/121263603723382233699)⟩

theorem checked2 : input2.check 18 strip243Cell2 strip243Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (81/280), (61/210), (-1/4), (-1163857879/5000000000), (4815207627/2500000000), (-33500000000000000000000/134825813531326000315071), 2⟩],
   [⟨5, (81/280), (61/210), 0, (79211663/5000000000), (4815207627/2500000000), (-16000000000000000000000/134825813531326000315071), 2⟩],
   (-2629115707797839056229797/4042120124112741123300000)⟩

theorem checked3 : input3.check 18 strip243Cell3 strip243Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip243Box0.domain 18)
  | 0 => some ⟨strip243Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip243Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip243Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip243Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip243Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip243

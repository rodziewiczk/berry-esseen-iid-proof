module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), (-1/2), (-4411682949/10000000000), (4511873351/2500000000), (-1105000000/1894986807), 3⟩],
   [⟨4, (17/60), (239/840), 0, (240620873/10000000000), (4511873351/2500000000), (-580000000/1894986807), 2⟩],
   (-606927173953927033469047981102580799/623250935969622278662109375000000000)⟩

theorem checked0 : input0.check 16 strip238Cell0 strip238Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), 0, (240620873/10000000000), (4511873351/2500000000), (-580000000/1894986807), 2⟩],
   [⟨4, (17/60), (239/840), (1/8), (369323499/2500000000), (4511873351/2500000000), (-448750000/1894986807), 2⟩],
   (-10009681863300000000/12764179168657864267)⟩

theorem checked1 : input1.check 16 strip238Cell1 strip238Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), (1/8), (369323499/2500000000), (4511873351/2500000000), (-448750000/1894986807), 2⟩],
   [⟨4, (17/60), (239/840), (3/16), (2103651673/10000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   (-289503481219212005439318639/408453733397051656544000000)⟩

theorem checked2 : input2.check 16 strip238Cell2 strip238Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (4549403919655243/16000000000000000), (239/840), (3/16), (569452817/2500000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   [⟨4, (4549403919655243/16000000000000000), (239/840), (1/4), (181891183/625000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   (-179900619553831021924947956935639523075124778688337/251831681754421755570213695774460084490403892250000)⟩

theorem checked3 : input3.check 16 strip238Cell3 strip238Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip238Box0.domain 16)
  | 0 => some ⟨strip238Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip238Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip238Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip238Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip238Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip238

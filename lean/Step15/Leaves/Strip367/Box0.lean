module

public import Step15.CountPlacement.Strip367

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip367

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (367/840), (1469/3360), 0, 0, (9605788471/5000000000), (-9765625000000000000000/33620259643639731436591), 2⟩, ⟨6, (1469/3360), (7/16), 0, 0, (19213032687/10000000000), (-1406250000000000000000/4803258171304752298889), 2⟩, ⟨6, (7/16), (1471/3360), 0, 0, (19214481407/10000000000), (-19843750000000000000000/67250684919682336427467), 2⟩, ⟨6, (1471/3360), (46/105), 0, 0, (19215923103/10000000000), (-4000000000000000000000/13451146170305375120449), 2⟩],
   [⟨6, (367/840), (46/105), (1/2), (252308439/500000000), (19215923103/10000000000), (-500000000000000000000/13451146170305375120449), 2⟩],
   (-565689653314356809404690014268171171917/6806340737607652944494000000000000000000)⟩

theorem checked0 : input0.check 15 strip367Cell0 strip367Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨7, (367/840), (46/105), (-1/2), (-2470804597/5000000000), (19215923103/10000000000), (-500000000000000000000/13451146170305375120449), 2⟩],
   [⟨7, (367/840), (46/105), 0, (34049507/1250000000), (19215923103/10000000000), (312500000000000000000/1401161059689576722271), 3⟩],
   (13545657031155431679/39137117898575000000)⟩

theorem checked1 : input1.check 15 strip367Cell1 strip367Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip367Box0.domain 15)
  | 0 => some ⟨strip367Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip367Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip367Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip367

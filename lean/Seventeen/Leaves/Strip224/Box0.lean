module

public import Seventeen.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip224

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (4/15), (15/56), (-1/2), (-4322706743/10000000000), (4564718499/2500000000), (-73750000000000000000000/127812117969684822389023), 3⟩],
   [⟨4, (4/15), (15/56), 0, (162390311/5000000000), (4564718499/2500000000), (-38750000000000000000000/127812117969684822389023), 2⟩],
   (-1108068914540602708412608025808794591/1080263032236157254375000000000000000)⟩

theorem checked0 : input0.check 17 strip224Cell0 strip224Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (4/15), (15/56), 0, (162390311/5000000000), (4564718499/2500000000), (-38750000000000000000000/127812117969684822389023), 2⟩],
   [⟨4, (4/15), (15/56), (1/8), (389606193/2500000000), (4564718499/2500000000), (-30000000000000000000000/127812117969684822389023), 2⟩],
   (-2847724091857421875/3456841703155703214)⟩

theorem checked1 : input1.check 17 strip224Cell1 strip224Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (4/15), (15/56), (1/8), (389606193/2500000000), (4564718499/2500000000), (-30000000000000000000000/127812117969684822389023), 2⟩],
   [⟨4, (4/15), (15/56), (3/16), (2183084011/10000000000), (4564718499/2500000000), (-25625000000000000000000/127812117969684822389023), 2⟩],
   (-164012219374397754975589/230456113543713547600000)⟩

theorem checked2 : input2.check 17 strip224Cell2 strip224Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (4533565474947459/17000000000000000), (15/56), (-13/16), (-7688483779/10000000000), (4564718499/2500000000), (-25625000000000000000000/127812117969684822389023), 2⟩],
   [⟨5, (4533565474947459/17000000000000000), (15/56), (-3/4), (-1404651767/2000000000), (4564718499/2500000000), (-21250000000000000000000/127812117969684822389023), 2⟩],
   (-106144974632460541747452848122314670933777845086149757/148008860190315882963992041255908911614973211460050000)⟩

theorem checked3 : input3.check 17 strip224Cell3 strip224Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip224Box0.domain 17)
  | 0 => some ⟨strip224Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip224Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip224Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip224Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip224Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip224

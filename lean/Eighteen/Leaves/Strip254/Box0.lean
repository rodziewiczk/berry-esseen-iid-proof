module

public import Eighteen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip254

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (127/420), (17/56), (-1/2), (-2339538199/5000000000), (19507651561/10000000000), (-7500000000000000000000/15172617877688732408479), 3⟩],
   [⟨5, (127/420), (17/56), 0, (84513167/10000000000), (19507651561/10000000000), (-32500000000000000000000/136553560899198591676311), 2⟩],
   (-1452266166134063256057918468644291300301/1910779735814450069230000000000000000000)⟩

theorem checked0 : input0.check 18 strip254Cell0 strip254Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (127/420), (509/1680), 0, (19643001/1000000000), (779873747/400000000), (-7937500000000000000000/34119476425489794067323), 2⟩],
   [⟨5, (127/420), (509/1680), (1/16), (204657361/2500000000), (779873747/400000000), (-2281250000000000000000/11373158808496598022441), 2⟩],
   (-39089311119140625/55408047909871393)⟩

theorem checked1 : input1.check 18 strip254Cell1 strip254Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (509/1680), (17/56), 0, (195659333/10000000000), (19507651561/10000000000), (-32500000000000000000000/136553560899198591676311), 2⟩],
   [⟨5, (509/1680), (17/56), (1/16), (817567561/10000000000), (19507651561/10000000000), (-3125000000000000000000/15172617877688732408479), 2⟩],
   (-130215788789625000000/180038357246530359431)⟩

theorem checked2 : input2.check 18 strip254Cell2 strip254Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (127/420), (509/1680), (1/16), (204657361/2500000000), (779873747/400000000), (-2281250000000000000000/11373158808496598022441), 2⟩],
   [⟨5, (127/420), (509/1680), (1/8), (288968427/2000000000), (779873747/400000000), (-5750000000000000000000/34119476425489794067323), 2⟩],
   (-29077571218369095753214779/45035661341143468230400000)⟩

theorem checked3 : input3.check 18 strip254Cell3 strip254Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (509/1680), (17/56), (1/16), (817567561/10000000000), (19507651561/10000000000), (-3125000000000000000000/15172617877688732408479), 2⟩],
   [⟨5, (509/1680), (17/56), (1/8), (1443592849/10000000000), (19507651561/10000000000), (-23750000000000000000000/136553560899198591676311), 2⟩],
   (-197080302565626380015652747/306065207319101611032700000)⟩

theorem checked4 : input4.check 18 strip254Cell4 strip254Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip254Box0.domain 18)
  | 0 => some ⟨strip254Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip254Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip254Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip254Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip254Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip254Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip254

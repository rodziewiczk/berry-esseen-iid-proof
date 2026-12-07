module

public import Eighteen.CountPlacement.Strip356

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip356

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (89/210), (95/224), 0, 0, (5241853761/2500000000), (-554687500000000000000/1834648816156189024887), 2⟩, ⟨7, (95/224), (713/1680), 0, 0, (5242337551/2500000000), (-22375000000000000000000/73392725712391776319293), 2⟩, ⟨7, (713/1680), (1427/3360), 0, 0, (10485638791/5000000000), (-45125000000000000000000/146798943060352357242657), 2⟩, ⟨7, (1427/3360), (17/40), 0, 0, (10486598591/5000000000), (-6500000000000000000000/20973197179799786488977), 2⟩],
   [⟨7, (89/210), (17/40), (1/2), (4997351153/10000000000), (10486598591/5000000000), (-500000000000000000000/6991065726599928829659), 2⟩],
   (-56345847310903318120346887123539091191/277972931725699293160000000000000000000)⟩

theorem checked0 : input0.check 18 strip356Cell0 strip356Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (89/210), (17/40), (-1/2), (-252939943/500000000), (10486598591/5000000000), (-500000000000000000000/6991065726599928829659), 2⟩],
   [⟨8, (89/210), (17/40), 0, (50292363/5000000000), (10486598591/5000000000), (1367187500000000000/8192655150018504143), 2⟩],
   (8168501250000/13304047271779)⟩

theorem checked1 : input1.check 18 strip356Cell1 strip356Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (89/210), (17/40), 0, (50292363/5000000000), (10486598591/5000000000), (1367187500000000000/8192655150018504143), 2⟩],
   [⟨8, (89/210), (17/40), (1/2), (5051129213/10000000000), (10486598591/5000000000), (3320312500000000000/8192655150018504143), 3⟩],
   (13393805749438969827/20666481198880000000)⟩

theorem checked2 : input2.check 18 strip356Cell2 strip356Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip356Box0.domain 18)
  | 0 => some ⟨strip356Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip356Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip356Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip356Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip356

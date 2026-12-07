module

public import Eighteen.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip277

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [(-1/8), (6193/4096)],
   [⟨5, (277/840), (139/420), (1/8), (302395817/2000000000), (1996399821/1000000000), (-3640625000000000000000/8734249215706831612677), 3⟩],
   [⟨5, (277/840), (139/420), (1/4), (554400719/2000000000), (1996399821/1000000000), (-343750000000000000000/970472135078536845853), 3⟩],
   (-5287981689796205932756813837097380377/4615788013199094793554687500000000000)⟩

theorem checked0 : input0.check 18 strip277Cell0 strip277Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (277/840), (139/420), (1/4), (554400719/2000000000), (1996399821/1000000000), (-343750000000000000000/970472135078536845853), 3⟩],
   [⟨5, (277/840), (139/420), (1/2), (5372276933/10000000000), (1996399821/1000000000), (-2000000000000000000000/8734249215706831612677), 2⟩],
   (-17505189553359375000/23632834627579365343)⟩

theorem checked1 : input1.check 18 strip277Cell1 strip277Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (277/840), (139/420), (-1/2), (-4960413363/10000000000), (1996399821/1000000000), (-2000000000000000000000/8734249215706831612677), 2⟩],
   [⟨6, (277/840), (139/420), 0, (92560559/10000000000), (1996399821/1000000000), (2500000000000000000/116456656234200607941), 2⟩],
   (9048186000000/73316708562119)⟩

theorem checked2 : input2.check 18 strip277Cell2 strip277Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (277/840), (139/420), 0, (92560559/10000000000), (1996399821/1000000000), (2500000000000000000/116456656234200607941), 2⟩],
   [⟨6, (277/840), (139/420), (1/4), (2627903933/10000000000), (1996399821/1000000000), (51250000000000000000/349369968702601823823), 2⟩],
   (4021416000000/6665155323829)⟩

theorem checked3 : input3.check 18 strip277Cell3 strip277Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (277/840), (139/420), (1/4), (2627903933/10000000000), (1996399821/1000000000), (51250000000000000000/349369968702601823823), 2⟩],
   [⟨6, (277/840), (139/420), (1/2), (1279289707/2500000000), (1996399821/1000000000), (95000000000000000000/349369968702601823823), 3⟩],
   (79422966000000/73316708562119)⟩

theorem checked4 : input4.check 18 strip277Cell4 strip277Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (277/840), (139/420), (-1/2), (-3931246099/10000000000), (1996399821/1000000000), (95000000000000000000/349369968702601823823), 3⟩],
   [⟨7, (277/840), (139/420), 0, (1628145913/10000000000), (1996399821/1000000000), (182500000000000000000/349369968702601823823), 4⟩],
   (899783357667198921/790050738815937500)⟩

theorem checked5 : input5.check 18 strip277Cell5 strip277Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip277Box0.domain 18)
  | 0 => some ⟨strip277Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip277Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip277Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip277Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip277Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip277Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip277Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip277

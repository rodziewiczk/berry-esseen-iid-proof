module

public import Seventeen.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip236

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (59/210), (79/280), 0, (102163017/2500000000), (9277864127/5000000000), (-55750000000000000000000/129890097746570878093531), 3⟩],
   [⟨4, (59/210), (79/280), (1/8), (814304769/5000000000), (9277864127/5000000000), (-47000000000000000000000/129890097746570878093531), 3⟩],
   (-100545733053494051616074360866249515437/83265798547739125335600000000000000000)⟩

theorem checked0 : input0.check 17 strip236Cell0 strip236Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (59/210), (79/280), (1/8), (814304769/5000000000), (9277864127/5000000000), (-47000000000000000000000/129890097746570878093531), 3⟩],
   [⟨4, (59/210), (79/280), (3/16), (1757953/7812500), (9277864127/5000000000), (-3875000000000000000000/11808190704233716190321), 2⟩],
   (-232641632440625000000/208164496369347813339)⟩

theorem checked1 : input1.check 17 strip236Cell1 strip236Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (59/210), (79/280), (-13/16), (-7785025059/10000000000), (9277864127/5000000000), (-3875000000000000000000/11808190704233716190321), 3⟩],
   [⟨5, (59/210), (79/280), (-3/4), (-895797463/1250000000), (9277864127/5000000000), (-38250000000000000000000/129890097746570878093531), 2⟩],
   (-210535367353085937500/208164496369347813339)⟩

theorem checked2 : input2.check 17 strip236Cell2 strip236Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (59/210), (79/280), (-3/4), (-895797463/1250000000), (9277864127/5000000000), (-38250000000000000000000/129890097746570878093531), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-4636766127/10000000000), (9277864127/5000000000), (-20750000000000000000000/129890097746570878093531), 2⟩],
   (-7554046611060144461945791/11102106473031883378080000)⟩

theorem checked3 : input3.check 17 strip236Cell3 strip236Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip236Box0.domain 17)
  | 0 => some ⟨strip236Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip236Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip236Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip236Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip236Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip236

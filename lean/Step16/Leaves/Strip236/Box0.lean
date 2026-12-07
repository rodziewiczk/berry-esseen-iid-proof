module

public import Step16.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip236

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [(3/2)],
   [⟨4, (59/210), (79/280), (-1/2), (-2218086351/5000000000), (90008503/50000000), (-17750000000/31502976043), 3⟩],
   [⟨4, (59/210), (79/280), (-1/4), (-2166951277/10000000000), (90008503/50000000), (-13375000000/31502976043), 3⟩],
   (-2346214686655427641222048529419019538841/1752152491889211778210000000000000000000)⟩

theorem checked0 : input0.check 16 strip236Cell0 strip236Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (79/280), (-1/4), (-2166951277/10000000000), (90008503/50000000), (-13375000000/31502976043), 3⟩],
   [⟨4, (59/210), (79/280), 0, (239150581/10000000000), (90008503/50000000), (-9000000000/31502976043), 2⟩],
   (-12069891468250000000/13478096091455475217)⟩

theorem checked1 : input1.check 16 strip236Cell1 strip236Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (79/280), 0, (239150581/10000000000), (90008503/50000000), (-9000000000/31502976043), 2⟩],
   [⟨4, (59/210), (79/280), (1/8), (295620051/2000000000), (90008503/50000000), (-6812500000/31502976043), 2⟩],
   (-123680552348500000000/175215249188921177821)⟩

theorem checked2 : input2.check 16 strip236Cell2 strip236Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (9/32), (1/8), (1631601589/10000000000), (17984368213/10000000000), (-312500000/1498697351), 2⟩],
   [⟨4, (59/210), (9/32), (5/32), (972643659/5000000000), (17984368213/10000000000), (-859375000/4496092053), 2⟩],
   (-32129650278820317986322021/45646626093450310004800000)⟩

theorem checked3 : input3.check 16 strip236Cell3 strip236Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (9/32), (473/1680), (1/8), (1631227201/10000000000), (17990155409/10000000000), (-4984375000/23612078973), 2⟩],
   [⟨4, (9/32), (473/1680), (5/32), (1944878971/10000000000), (17990155409/10000000000), (-4574218750/23612078973), 2⟩],
   (-187909787454202845670933/267353412844262386875000)⟩

theorem checked4 : input4.check 16 strip236Cell4 strip236Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (473/1680), (947/3360), (1/8), (1630909379/10000000000), (4498983217/2500000000), (-1261718750/5904915471), 2⟩],
   [⟨4, (473/1680), (947/3360), (5/32), (972263727/5000000000), (4498983217/2500000000), (-2318359375/11809830942), 2⟩],
   (-43875046056909423439483911/62515791956463566837050000)⟩

theorem checked5 : input5.check 16 strip236Cell5 strip236Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (947/3360), (79/280), (1/8), (1630648033/10000000000), (90008503/50000000), (-6812500000/31502976043), 2⟩],
   [⟨4, (947/3360), (79/280), (5/32), (1944232671/10000000000), (90008503/50000000), (-6265625000/31502976043), 2⟩],
   (-82881289222095433685121261/118267834800215294283050000)⟩

theorem checked6 : input6.check 16 strip236Cell6 strip236Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip236Box0.domain 16)
  | 0 => some ⟨strip236Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip236Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip236Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip236Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip236Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip236Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip236Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip236Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip236

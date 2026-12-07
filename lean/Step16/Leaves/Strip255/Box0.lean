module

public import Step16.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip255

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (17/56), (32/105), 0, (194913881/5000000000), (4603065133/2500000000), (-11500000000/24166091943), 3⟩],
   [⟨4, (17/56), (32/105), (1/8), (1610510717/10000000000), (4603065133/2500000000), (-9859375000/24166091943), 3⟩],
   (-1186188156600665078517502459901910201/941680623693205825000000000000000000)⟩

theorem checked0 : input0.check 16 strip255Cell0 strip255Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (17/56), (73/240), (1/8), (1709587183/10000000000), (3680428719/2000000000), (-2781250000/6900803847), 3⟩],
   [⟨4, (17/56), (73/240), (3/16), (2334626523/10000000000), (3680428719/2000000000), (-2546875000/6900803847), 3⟩],
   (-4556093231093750000/3911267070068222501)⟩

theorem checked1 : input1.check 16 strip255Cell1 strip255Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (73/240), (32/105), (1/8), (214644271/1250000000), (4603065133/2500000000), (-9859375000/24166091943), 3⟩],
   [⟨4, (73/240), (32/105), (3/16), (585540357/2500000000), (4603065133/2500000000), (-9039062500/24166091943), 3⟩],
   (-222551139026109375000/189082822080252012913)⟩

theorem checked2 : input2.check 16 strip255Cell2 strip255Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (17/56), (32/105), (-13/16), (-3932277519/5000000000), (4603065133/2500000000), (-9039062500/24166091943), 3⟩],
   [⟨5, (17/56), (32/105), (-3/4), (-3630477153/5000000000), (4603065133/2500000000), (-8218750000/24166091943), 2⟩],
   (-7094831033593750/6647157343716747)⟩

theorem checked3 : input3.check 16 strip255Cell3 strip255Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (17/56), (32/105), (-3/4), (-3630477153/5000000000), (4603065133/2500000000), (-8218750000/24166091943), 2⟩],
   [⟨5, (17/56), (32/105), (-1/2), (-23914379/50000000), (4603065133/2500000000), (-4937500000/24166091943), 2⟩],
   (-934376489875000000/1469021772961401087)⟩

theorem checked4 : input4.check 16 strip255Cell4 strip255Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (17/56), (32/105), (-1/2), (-23914379/50000000), (4603065133/2500000000), (-4937500000/24166091943), 2⟩],
   [⟨5, (17/56), (32/105), 0, (336011377/10000000000), (4603065133/2500000000), (26000000000000000000000/386657471172096664367793), 2⟩],
   (-4831666771069619592949439/7345108864807005435000000)⟩

theorem checked5 : input5.check 16 strip255Cell5 strip255Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip255Box0.domain 16)
  | 0 => some ⟨strip255Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip255Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip255Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip255Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip255Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip255Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip255Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip255

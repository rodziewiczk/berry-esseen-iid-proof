module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input73 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (4295416890904901/16000000000000000), (1/8), (1651365533/10000000000), (17726404033/10000000000), (-170416890904901/1772640403200000), 2⟩],
   [⟨4, (15/56), (4295416890904901/16000000000000000), (3/16), (1141142853/5000000000), (17726404033/10000000000), (-107916890904901/1772640403200000), 2⟩],
   (-14367043352804257240010003242312421368960000/70626339226692062977847136786180787310723527)⟩

theorem checked73 : input73.check 16 strip225Cell73 strip225Box6.domain := by decide +kernel

def input74 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (15/56), (901/3360), (-13/16), (-7338270351/10000000000), (17719945173/10000000000), (-5406250000/93029712153), 2⟩],
   [⟨5, (15/56), (901/3360), (-25/32), (-6978179983/10000000000), (17719945173/10000000000), (-3765625000/93029712153), 2⟩],
   (-308616236457375000/2222454560261637323)⟩

theorem checked74 : input74.check 16 strip225Cell74 strip225Box6.domain := by decide +kernel

def input75 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (901/3360), (451/1680), (-13/16), (-7345784359/10000000000), (17726170489/10000000000), (-2828125000/46531197531), 2⟩],
   [⟨5, (901/3360), (451/1680), (-25/32), (-6986257593/10000000000), (17726170489/10000000000), (-2007812500/46531197531), 2⟩],
   (-248056873153241250000/1669660417251829770259)⟩

theorem checked75 : input75.check 16 strip225Cell75 strip225Box6.domain := by decide +kernel

def input76 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (15/56), (451/1680), (-25/32), (-43990973/62500000), (17726170489/10000000000), (-2007812500/46531197531), 2⟩],
   [⟨5, (15/56), (451/1680), (-3/4), (-3339183261/5000000000), (17726170489/10000000000), (-1187500000/46531197531), 2⟩],
   (-20590027158706250/278080924031328069)⟩

theorem checked76 : input76.check 16 strip225Cell76 strip225Box6.domain := by decide +kernel

def input77 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (451/1680), (43/160), (-13/16), (-183830187/250000000), (17732385627/10000000000), (-46875000/738849401), 2⟩],
   [⟨5, (451/1680), (43/160), (-25/32), (-3497121419/5000000000), (17732385627/10000000000), (-101562500/2216548203), 2⟩],
   (-4726964168484466902861241122083612304887/29865699035961127242750000000000000000000)⟩

theorem checked77 : input77.check 16 strip225Cell77 strip225Box6.domain := by decide +kernel

def input78 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (43/160), (113/420), (-13/16), (-7360540291/10000000000), (8869295299/5000000000), (-6156250000/93127600629), 2⟩],
   [⟨5, (43/160), (113/420), (-25/32), (-1750534077/2500000000), (8869295299/5000000000), (-4515625000/93127600629), 2⟩],
   (-6135260226819995982958808199849043197/36527496446803895656250000000000000000)⟩

theorem checked78 : input78.check 16 strip225Cell78 strip225Box6.domain := by decide +kernel

def input79 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (451/1680), (113/420), (-25/32), (-7054375849/10000000000), (8869295299/5000000000), (-4515625000/93127600629), 2⟩],
   [⟨5, (451/1680), (113/420), (-3/4), (-1673820921/2500000000), (8869295299/5000000000), (-2875000000/93127600629), 2⟩],
   (-74210220938542500000/793005599139799911107)⟩

theorem checked79 : input79.check 16 strip225Cell79 strip225Box6.domain := by decide +kernel

def input80 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-3/4), (-849908961/1250000000), (8869295299/5000000000), (-2875000000/93127600629), 2⟩],
   [⟨5, (15/56), (113/420), (-1/2), (-245167243/625000000), (8869295299/5000000000), (820000000000000000000/7450208052001862552013), 2⟩],
   (60465044039609772283/170217678840937500000)⟩

theorem checked80 : input80.check 16 strip225Cell80 strip225Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip225Box6.domain 16)
  | 73 => some ⟨strip225Cell73, input73.certify checked73⟩
  | 74 => some ⟨strip225Cell74, input74.certify checked74⟩
  | 75 => some ⟨strip225Cell75, input75.certify checked75⟩
  | 76 => some ⟨strip225Cell76, input76.certify checked76⟩
  | 77 => some ⟨strip225Cell77, input77.certify checked77⟩
  | 78 => some ⟨strip225Cell78, input78.certify checked78⟩
  | 79 => some ⟨strip225Cell79, input79.certify checked79⟩
  | 80 => some ⟨strip225Cell80, input80.certify checked80⟩
  | _ => none

theorem covers6 : strip225Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step16.Leaves.Strip225

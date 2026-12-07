module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4060447/5000000), (3756693/2500000), (25637989/10000000)⟩],
    .empty⟩

theorem checked1386 : row1386.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8093383/10000000), (14935669/10000000), (25534601/10000000)⟩],
    .empty⟩

theorem checked1387 : row1387.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2022773/2500000), (7393687/5000000), (25455531/10000000)⟩],
    .empty⟩

theorem checked1388 : row1388.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8087203/10000000), (14639297/10000000), (12686261/5000000)⟩],
    .empty⟩

theorem checked1389 : row1389.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(806373/1000000), (3617227/2500000), (6316707/2500000)⟩],
    .empty⟩

theorem checked1390 : row1390.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2014167/2500000), (14323241/10000000), (25176193/10000000)⟩],
    .empty⟩

theorem checked1391 : row1391.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4024017/5000000), (7091009/5000000), (1254091/500000)⟩],
    .empty⟩

theorem checked1392 : row1392.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8012399/10000000), (14010551/10000000), (998293/400000)⟩],
    .empty⟩

theorem checked1393 : row1393.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8000657/10000000), (1386983/1000000), (24855731/10000000)⟩],
    .empty⟩

theorem checked1394 : row1394.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7969717/10000000), (6854129/5000000), (24732279/10000000)⟩],
    .empty⟩

theorem checked1395 : row1395.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3977461/5000000), (13568107/10000000), (24623699/10000000)⟩],
    .empty⟩

theorem checked1396 : row1396.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(124041/156250), (13428253/10000000), (12255851/5000000)⟩],
    .empty⟩

theorem checked1397 : row1397.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1575887/2000000), (3316973/2500000), (12153707/5000000)⟩],
    .empty⟩

theorem checked1398 : row1398.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7794039/10000000), (2625747/2000000), (23991531/10000000)⟩],
    .empty⟩

theorem checked1399 : row1399.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed099 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1386, checked1386⟩
  | ⟨1, _⟩ => ⟨row1387, checked1387⟩
  | ⟨2, _⟩ => ⟨row1388, checked1388⟩
  | ⟨3, _⟩ => ⟨row1389, checked1389⟩
  | ⟨4, _⟩ => ⟨row1390, checked1390⟩
  | ⟨5, _⟩ => ⟨row1391, checked1391⟩
  | ⟨6, _⟩ => ⟨row1392, checked1392⟩
  | ⟨7, _⟩ => ⟨row1393, checked1393⟩
  | ⟨8, _⟩ => ⟨row1394, checked1394⟩
  | ⟨9, _⟩ => ⟨row1395, checked1395⟩
  | ⟨10, _⟩ => ⟨row1396, checked1396⟩
  | ⟨11, _⟩ => ⟨row1397, checked1397⟩
  | ⟨12, _⟩ => ⟨row1398, checked1398⟩
  | ⟨13, _⟩ => ⟨row1399, checked1399⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

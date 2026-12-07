module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(74809/80000), (15264799/10000000), (5169323/2000000)⟩],
    .empty⟩

theorem checked1386 : row1386.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9349683/10000000), (15204279/10000000), (1288427/500000)⟩],
    .empty⟩

theorem checked1387 : row1387.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(232797/250000), (15014713/10000000), (25654631/10000000)⟩],
    .empty⟩

theorem checked1388 : row1388.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9306847/10000000), (14863561/10000000), (25568859/10000000)⟩],
    .empty⟩

theorem checked1389 : row1389.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(930003/1000000), (459773/312500), (12739647/5000000)⟩],
    .empty⟩

theorem checked1390 : row1390.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(463421/500000), (7268509/5000000), (12682441/5000000)⟩],
    .empty⟩

theorem checked1391 : row1391.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9258069/10000000), (14386957/10000000), (1263399/500000)⟩],
    .empty⟩

theorem checked1392 : row1392.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4606521/5000000), (2841587/2000000), (314217/125000)⟩],
    .empty⟩

theorem checked1393 : row1393.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1149901/1250000), (14064693/10000000), (1564587/625000)⟩],
    .empty⟩

theorem checked1394 : row1394.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(572567/625000), (13898101/10000000), (4981069/2000000)⟩],
    .empty⟩

theorem checked1395 : row1395.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4571909/5000000), (1719447/1250000), (24794537/10000000)⟩],
    .empty⟩

theorem checked1396 : row1396.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4562441/5000000), (1701677/1250000), (385631/156250)⟩],
    .empty⟩

theorem checked1397 : row1397.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9056743/10000000), (3362071/2500000), (24476729/10000000)⟩],
    .empty⟩

theorem checked1398 : row1398.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8958889/10000000), (13306957/10000000), (6039249/2500000)⟩],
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

end Sharp.Step16.Projection

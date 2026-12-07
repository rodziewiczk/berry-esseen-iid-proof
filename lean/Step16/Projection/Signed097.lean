module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1290623/1250000), (14830473/10000000), (27809607/10000000)⟩],
    .empty⟩

theorem checked1358 : row1358.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5159371/5000000), (1850741/1250000), (13870661/5000000)⟩],
    .empty⟩

theorem checked1359 : row1359.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25697/25000), (7366769/5000000), (6910521/2500000)⟩],
    .empty⟩

theorem checked1360 : row1360.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1283877/1250000), (7321953/5000000), (3446351/1250000)⟩],
    .empty⟩

theorem checked1361 : row1361.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10262467/10000000), (3638937/2500000), (687451/250000)⟩],
    .empty⟩

theorem checked1362 : row1362.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10253157/10000000), (3616927/2500000), (13711899/5000000)⟩],
    .empty⟩

theorem checked1363 : row1363.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10220509/10000000), (14356533/10000000), (27328003/10000000)⟩],
    .empty⟩

theorem checked1364 : row1364.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10209693/10000000), (1783597/1250000), (13625447/5000000)⟩],
    .empty⟩

theorem checked1365 : row1365.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2549533/2500000), (14181149/10000000), (27172363/10000000)⟩],
    .empty⟩

theorem checked1366 : row1366.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10163461/10000000), (14070691/10000000), (27072571/10000000)⟩],
    .empty⟩

theorem checked1367 : row1367.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(406017/400000), (111867/80000), (3373909/1250000)⟩],
    .empty⟩

theorem checked1368 : row1368.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2530617/2500000), (13896203/10000000), (5374523/2000000)⟩],
    .empty⟩

theorem checked1369 : row1369.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10027143/10000000), (3444323/2500000), (13317267/5000000)⟩],
    .empty⟩

theorem checked1370 : row1370.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4981231/5000000), (1711309/1250000), (26422681/10000000)⟩],
    .empty⟩

theorem checked1371 : row1371.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed097 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1358, checked1358⟩
  | ⟨1, _⟩ => ⟨row1359, checked1359⟩
  | ⟨2, _⟩ => ⟨row1360, checked1360⟩
  | ⟨3, _⟩ => ⟨row1361, checked1361⟩
  | ⟨4, _⟩ => ⟨row1362, checked1362⟩
  | ⟨5, _⟩ => ⟨row1363, checked1363⟩
  | ⟨6, _⟩ => ⟨row1364, checked1364⟩
  | ⟨7, _⟩ => ⟨row1365, checked1365⟩
  | ⟨8, _⟩ => ⟨row1366, checked1366⟩
  | ⟨9, _⟩ => ⟨row1367, checked1367⟩
  | ⟨10, _⟩ => ⟨row1368, checked1368⟩
  | ⟨11, _⟩ => ⟨row1369, checked1369⟩
  | ⟨12, _⟩ => ⟨row1370, checked1370⟩
  | ⟨13, _⟩ => ⟨row1371, checked1371⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

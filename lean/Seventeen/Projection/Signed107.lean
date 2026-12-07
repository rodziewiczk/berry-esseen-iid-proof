module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2523471/5000000), (15380311/10000000), (3484981/2000000)⟩],
    .empty⟩

theorem checked1498 : row1498.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2526679/5000000), (1516017/1000000), (17445619/10000000)⟩],
    .empty⟩

theorem checked1499 : row1499.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2538697/5000000), (7440989/5000000), (2184743/1250000)⟩],
    .empty⟩

theorem checked1500 : row1500.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1274519/2500000), (2920619/2000000), (17496549/10000000)⟩],
    .empty⟩

theorem checked1501 : row1501.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(639409/1250000), (1790459/1250000), (17501679/10000000)⟩],
    .empty⟩

theorem checked1502 : row1502.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5128869/10000000), (14043861/10000000), (2186699/1250000)⟩],
    .empty⟩

theorem checked1503 : row1503.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(642347/1250000), (2752763/2000000), (17472549/10000000)⟩],
    .empty⟩

theorem checked1504 : row1504.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1281073/2500000), (6728387/5000000), (2176829/1250000)⟩],
    .empty⟩

theorem checked1505 : row1505.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5126613/10000000), (13176681/10000000), (17368607/10000000)⟩],
    .empty⟩

theorem checked1506 : row1506.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(320317/625000), (806051/625000), (17310429/10000000)⟩],
    .empty⟩

theorem checked1507 : row1507.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636167/1250000), (12590013/10000000), (1720523/1000000)⟩],
    .empty⟩

theorem checked1508 : row1508.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5080017/10000000), (3080547/2500000), (8561853/5000000)⟩],
    .empty⟩

theorem checked1509 : row1509.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(504657/1000000), (12029169/10000000), (8503739/5000000)⟩],
    .empty⟩

theorem checked1510 : row1510.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2489927/5000000), (1470301/1250000), (16736169/10000000)⟩],
    .empty⟩

theorem checked1511 : row1511.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed107 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1498, checked1498⟩
  | ⟨1, _⟩ => ⟨row1499, checked1499⟩
  | ⟨2, _⟩ => ⟨row1500, checked1500⟩
  | ⟨3, _⟩ => ⟨row1501, checked1501⟩
  | ⟨4, _⟩ => ⟨row1502, checked1502⟩
  | ⟨5, _⟩ => ⟨row1503, checked1503⟩
  | ⟨6, _⟩ => ⟨row1504, checked1504⟩
  | ⟨7, _⟩ => ⟨row1505, checked1505⟩
  | ⟨8, _⟩ => ⟨row1506, checked1506⟩
  | ⟨9, _⟩ => ⟨row1507, checked1507⟩
  | ⟨10, _⟩ => ⟨row1508, checked1508⟩
  | ⟨11, _⟩ => ⟨row1509, checked1509⟩
  | ⟨12, _⟩ => ⟨row1510, checked1510⟩
  | ⟨13, _⟩ => ⟨row1511, checked1511⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

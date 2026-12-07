module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5467987/10000000), (3876909/2500000), (17546627/10000000)⟩],
    .empty⟩

theorem checked1498 : row1498.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(547327/1000000), (7642771/5000000), (1756477/1000000)⟩],
    .empty⟩

theorem checked1499 : row1499.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5498837/10000000), (750361/500000), (17596113/10000000)⟩],
    .empty⟩

theorem checked1500 : row1500.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1104167/2000000), (3682053/2500000), (17613777/10000000)⟩],
    .empty⟩

theorem checked1501 : row1501.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(44313/80000), (14448667/10000000), (1761801/1000000)⟩],
    .empty⟩

theorem checked1502 : row1502.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1110717/2000000), (14168737/10000000), (4402267/2500000)⟩],
    .empty⟩

theorem checked1503 : row1503.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2782059/5000000), (13888573/10000000), (4396803/2500000)⟩],
    .empty⟩

theorem checked1504 : row1504.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(277359/500000), (42437/31250), (1095441/625000)⟩],
    .empty⟩

theorem checked1505 : row1505.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5549637/10000000), (13299627/10000000), (4370077/2500000)⟩],
    .empty⟩

theorem checked1506 : row1506.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5547983/10000000), (6509819/5000000), (17421447/10000000)⟩],
    .empty⟩

theorem checked1507 : row1507.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(550763/1000000), (508213/400000), (8656689/5000000)⟩],
    .empty⟩

theorem checked1508 : row1508.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1374423/2500000), (621867/500000), (17231257/10000000)⟩],
    .empty⟩

theorem checked1509 : row1509.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1510 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1365149/2500000), (12142653/10000000), (8556527/5000000)⟩],
    .empty⟩

theorem checked1510 : row1510.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1511 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5389537/10000000), (5937857/5000000), (16841707/10000000)⟩],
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

end Sharp.Step16.Projection

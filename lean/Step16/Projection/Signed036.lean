module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5743603/10000000), (13610529/10000000), (9520481/5000000)⟩],
    .empty⟩

theorem checked504 : row504.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5747641/10000000), (13592177/10000000), (3806123/2000000)⟩],
    .empty⟩

theorem checked505 : row505.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5751189/10000000), (6752217/5000000), (19018547/10000000)⟩],
    .empty⟩

theorem checked506 : row506.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1438561/2500000), (104726/78125), (9502387/5000000)⟩],
    .empty⟩

theorem checked507 : row507.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1433959/2500000), (6638987/5000000), (18964887/10000000)⟩],
    .empty⟩

theorem checked508 : row508.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(717237/1250000), (1317871/1000000), (9473897/5000000)⟩],
    .empty⟩

theorem checked509 : row509.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1147891/2000000), (3269893/2500000), (4732259/2500000)⟩],
    .empty⟩

theorem checked510 : row510.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(574051/1000000), (1622571/1250000), (18908627/10000000)⟩],
    .empty⟩

theorem checked511 : row511.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(287053/500000), (12881703/10000000), (18886581/10000000)⟩],
    .empty⟩

theorem checked512 : row512.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(358819/625000), (1597873/1250000), (9431457/5000000)⟩],
    .empty⟩

theorem checked513 : row513.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2856941/5000000), (1265163/1000000), (470169/250000)⟩],
    .empty⟩

theorem checked514 : row514.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5712909/10000000), (251149/200000), (2347493/1250000)⟩],
    .empty⟩

theorem checked515 : row515.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2850099/5000000), (2492679/2000000), (3742397/2000000)⟩],
    .empty⟩

theorem checked516 : row516.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5667051/10000000), (12369471/10000000), (9286019/5000000)⟩,
     ⟨(2057237/5000000), (7879447/10000000), (2248601/2000000)⟩],
    .empty⟩

theorem checked517 : row517.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed036 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row504, checked504⟩
  | ⟨1, _⟩ => ⟨row505, checked505⟩
  | ⟨2, _⟩ => ⟨row506, checked506⟩
  | ⟨3, _⟩ => ⟨row507, checked507⟩
  | ⟨4, _⟩ => ⟨row508, checked508⟩
  | ⟨5, _⟩ => ⟨row509, checked509⟩
  | ⟨6, _⟩ => ⟨row510, checked510⟩
  | ⟨7, _⟩ => ⟨row511, checked511⟩
  | ⟨8, _⟩ => ⟨row512, checked512⟩
  | ⟨9, _⟩ => ⟨row513, checked513⟩
  | ⟨10, _⟩ => ⟨row514, checked514⟩
  | ⟨11, _⟩ => ⟨row515, checked515⟩
  | ⟨12, _⟩ => ⟨row516, checked516⟩
  | ⟨13, _⟩ => ⟨row517, checked517⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

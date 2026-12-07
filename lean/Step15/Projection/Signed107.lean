module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5970669/10000000), (783101/500000), (17694307/10000000)⟩],
    .empty⟩

theorem checked1498 : row1498.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5974339/10000000), (15437633/10000000), (17709411/10000000)⟩],
    .empty⟩

theorem checked1499 : row1499.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3000823/5000000), (7579577/5000000), (8869787/5000000)⟩],
    .empty⟩

theorem checked1500 : row1500.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3012571/5000000), (2975999/2000000), (1109757/625000)⟩],
    .empty⟩

theorem checked1501 : row1501.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(241787/400000), (2920061/2000000), (17759269/10000000)⟩],
    .empty⟩

theorem checked1502 : row1502.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1515029/2500000), (1790029/1250000), (17749303/10000000)⟩],
    .empty⟩

theorem checked1503 : row1503.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6071359/10000000), (7019963/5000000), (8863237/5000000)⟩],
    .empty⟩

theorem checked1504 : row1504.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(605131/1000000), (13729217/10000000), (8831837/5000000)⟩],
    .empty⟩

theorem checked1505 : row1505.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6053921/10000000), (13448863/10000000), (8808031/5000000)⟩],
    .empty⟩

theorem checked1506 : row1506.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1210427/2000000), (1646091/1250000), (548637/312500)⟩,
     ⟨(3880529/10000000), (3809761/5000000), (512287/500000)⟩],
    .empty⟩

theorem checked1507 : row1507.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6006113/10000000), (12845577/10000000), (8722503/5000000)⟩,
     ⟨(3859157/10000000), (3723343/5000000), (10177851/10000000)⟩],
    .empty⟩

theorem checked1508 : row1508.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5995469/10000000), (98261/78125), (694487/400000)⟩,
     ⟨(38373/100000), (7279329/10000000), (631923/625000)⟩],
    .empty⟩

theorem checked1509 : row1509.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1190781/2000000), (3070193/2500000), (4310411/2500000)⟩,
     ⟨(3812019/10000000), (7109409/10000000), (2006151/2000000)⟩],
    .empty⟩

theorem checked1510 : row1510.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1511 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(734737/1250000), (3003407/2500000), (848513/500000)⟩],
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

end Sharp.Step15.Projection

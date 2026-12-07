module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19034423/10000000), (4250781/2000000), (1477777/400000)⟩],
    .empty⟩

theorem checked4564 : row4564.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4748381/2500000), (20717383/10000000), (9125753/2500000)⟩],
    .empty⟩

theorem checked4565 : row4565.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18930581/10000000), (20183387/10000000), (18017859/5000000)⟩],
    .empty⟩

theorem checked4566 : row4566.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1177557/625000), (9824277/5000000), (1777053/500000)⟩],
    .empty⟩

theorem checked4567 : row4567.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2335439/1250000), (9541171/5000000), (34995941/10000000)⟩],
    .empty⟩

theorem checked4568 : row4568.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4625571/2500000), (18517949/10000000), (17213863/5000000)⟩],
    .empty⟩

theorem checked4569 : row4569.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2292239/1250000), (17985547/10000000), (3386123/1000000)⟩],
    .empty⟩

theorem checked4570 : row4570.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3622179/2000000), (2179421/1250000), (16625177/5000000)⟩],
    .empty⟩

theorem checked4571 : row4571.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17863049/10000000), (16897703/10000000), (32620439/10000000)⟩],
    .empty⟩

theorem checked4572 : row4572.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(27493/15625), (511361/312500), (15986353/5000000)⟩],
    .empty⟩

theorem checked4573 : row4573.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(863803/500000), (7904943/5000000), (31288743/10000000)⟩],
    .empty⟩

theorem checked4574 : row4574.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16973413/10000000), (15285097/10000000), (15304583/5000000)⟩],
    .empty⟩

theorem checked4575 : row4575.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8258519/5000000), (1474313/1000000), (29726629/10000000)⟩],
    .empty⟩

theorem checked4576 : row4576.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15738751/10000000), (14230137/10000000), (28281967/10000000)⟩],
    .empty⟩

theorem checked4577 : row4577.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed326 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4564, checked4564⟩
  | ⟨1, _⟩ => ⟨row4565, checked4565⟩
  | ⟨2, _⟩ => ⟨row4566, checked4566⟩
  | ⟨3, _⟩ => ⟨row4567, checked4567⟩
  | ⟨4, _⟩ => ⟨row4568, checked4568⟩
  | ⟨5, _⟩ => ⟨row4569, checked4569⟩
  | ⟨6, _⟩ => ⟨row4570, checked4570⟩
  | ⟨7, _⟩ => ⟨row4571, checked4571⟩
  | ⟨8, _⟩ => ⟨row4572, checked4572⟩
  | ⟨9, _⟩ => ⟨row4573, checked4573⟩
  | ⟨10, _⟩ => ⟨row4574, checked4574⟩
  | ⟨11, _⟩ => ⟨row4575, checked4575⟩
  | ⟨12, _⟩ => ⟨row4576, checked4576⟩
  | ⟨13, _⟩ => ⟨row4577, checked4577⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

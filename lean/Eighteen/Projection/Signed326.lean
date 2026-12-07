module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1652567/1000000), (5231741/2500000), (9169813/2500000)⟩],
    .empty⟩

theorem checked4564 : row4564.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16493411/10000000), (2549699/1250000), (36244043/10000000)⟩],
    .empty⟩

theorem checked4565 : row4565.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1644019/1000000), (1986947/1000000), (7156347/2000000)⟩],
    .empty⟩

theorem checked4566 : row4566.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16363279/10000000), (2417553/1250000), (35291813/10000000)⟩],
    .empty⟩

theorem checked4567 : row4567.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(811589/500000), (146751/78125), (4344333/1250000)⟩],
    .empty⟩

theorem checked4568 : row4568.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16079003/10000000), (18229423/10000000), (34194059/10000000)⟩],
    .empty⟩

theorem checked4569 : row4569.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15935891/10000000), (17702681/10000000), (33631583/10000000)⟩],
    .empty⟩

theorem checked4570 : row4570.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3148481/2000000), (1073199/625000), (33027773/10000000)⟩],
    .empty⟩

theorem checked4571 : row4571.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15530341/10000000), (4160603/2500000), (6480927/2000000)⟩],
    .empty⟩

theorem checked4572 : row4572.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7650363/5000000), (8058499/5000000), (31763411/10000000)⟩],
    .empty⟩

theorem checked4573 : row4573.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15028637/10000000), (15574591/10000000), (31087997/10000000)⟩],
    .empty⟩

theorem checked4574 : row4574.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14767643/10000000), (15058209/10000000), (3041441/1000000)⟩],
    .empty⟩

theorem checked4575 : row4575.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14373813/10000000), (14527059/10000000), (29539281/10000000)⟩],
    .empty⟩

theorem checked4576 : row4576.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3422801/2500000), (14022183/10000000), (28097789/10000000)⟩],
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

end Sharp.Eighteen.Projection

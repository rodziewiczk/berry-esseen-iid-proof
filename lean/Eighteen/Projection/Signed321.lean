module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2668423/1250000), (18379427/10000000), (8930241/2000000)⟩],
    .empty⟩

theorem checked4494 : row4494.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21226683/10000000), (18220523/10000000), (5531239/1250000)⟩],
    .empty⟩

theorem checked4495 : row4495.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2110393/1000000), (18006521/10000000), (43847481/10000000)⟩],
    .empty⟩

theorem checked4496 : row4496.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(41897/20000), (17769831/10000000), (43424363/10000000)⟩],
    .empty⟩

theorem checked4497 : row4497.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1301117/625000), (17556689/10000000), (10754331/2500000)⟩],
    .empty⟩

theorem checked4498 : row4498.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20681643/10000000), (8671273/5000000), (8521387/2000000)⟩],
    .empty⟩

theorem checked4499 : row4499.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4108679/2000000), (4282557/2500000), (42195497/10000000)⟩],
    .empty⟩

theorem checked4500 : row4500.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20401517/10000000), (8459199/5000000), (5222749/1250000)⟩],
    .empty⟩

theorem checked4501 : row4501.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20254583/10000000), (1670589/1000000), (41365523/10000000)⟩],
    .empty⟩

theorem checked4502 : row4502.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20105813/10000000), (16495203/10000000), (40948149/10000000)⟩],
    .empty⟩

theorem checked4503 : row4503.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19927421/10000000), (16264517/10000000), (20256091/5000000)⟩],
    .empty⟩

theorem checked4504 : row4504.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(790827/400000), (3211083/2000000), (40088383/10000000)⟩],
    .empty⟩

theorem checked4505 : row4505.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1937487/1000000), (7923047/5000000), (39261179/10000000)⟩],
    .empty⟩

theorem checked4506 : row4506.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18948293/10000000), (15618951/10000000), (4800363/1250000)⟩],
    .empty⟩

theorem checked4507 : row4507.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed321 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4494, checked4494⟩
  | ⟨1, _⟩ => ⟨row4495, checked4495⟩
  | ⟨2, _⟩ => ⟨row4496, checked4496⟩
  | ⟨3, _⟩ => ⟨row4497, checked4497⟩
  | ⟨4, _⟩ => ⟨row4498, checked4498⟩
  | ⟨5, _⟩ => ⟨row4499, checked4499⟩
  | ⟨6, _⟩ => ⟨row4500, checked4500⟩
  | ⟨7, _⟩ => ⟨row4501, checked4501⟩
  | ⟨8, _⟩ => ⟨row4502, checked4502⟩
  | ⟨9, _⟩ => ⟨row4503, checked4503⟩
  | ⟨10, _⟩ => ⟨row4504, checked4504⟩
  | ⟨11, _⟩ => ⟨row4505, checked4505⟩
  | ⟨12, _⟩ => ⟨row4506, checked4506⟩
  | ⟨13, _⟩ => ⟨row4507, checked4507⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

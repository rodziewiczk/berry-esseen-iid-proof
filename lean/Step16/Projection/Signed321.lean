module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12209033/5000000), (18640673/10000000), (44863507/10000000)⟩],
    .empty⟩

theorem checked4494 : row4494.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3034729/1250000), (9238357/5000000), (44458709/10000000)⟩],
    .empty⟩

theorem checked4495 : row4495.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24136561/10000000), (18258493/10000000), (11013383/2500000)⟩],
    .empty⟩

theorem checked4496 : row4496.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2395301/1000000), (9007003/5000000), (2181237/500000)⟩],
    .empty⟩

theorem checked4497 : row4497.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11901461/5000000), (17796773/10000000), (43215077/10000000)⟩],
    .empty⟩

theorem checked4498 : row4498.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11822707/5000000), (17577817/10000000), (42801489/10000000)⟩],
    .empty⟩

theorem checked4499 : row4499.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23486747/10000000), (3472299/2000000), (8477503/2000000)⟩],
    .empty⟩

theorem checked4500 : row4500.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2332399/1000000), (17145703/10000000), (10492879/2500000)⟩],
    .empty⟩

theorem checked4501 : row4501.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(361789/156250), (8464281/5000000), (41552013/10000000)⟩],
    .empty⟩

theorem checked4502 : row4502.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5745993/2500000), (8356997/5000000), (20566111/5000000)⟩],
    .empty⟩

theorem checked4503 : row4503.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11387573/5000000), (8238129/5000000), (20345599/5000000)⟩],
    .empty⟩

theorem checked4504 : row4504.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22595669/10000000), (2032923/1250000), (20132541/5000000)⟩],
    .empty⟩

theorem checked4505 : row4505.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22145867/10000000), (4012429/2500000), (39436077/10000000)⟩],
    .empty⟩

theorem checked4506 : row4506.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5414401/2500000), (15815877/10000000), (19287/5000)⟩],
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

end Sharp.Step16.Projection

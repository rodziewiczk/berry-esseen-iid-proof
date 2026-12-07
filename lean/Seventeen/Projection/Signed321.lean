module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22776327/10000000), (9249557/5000000), (5593551/1250000)⟩],
    .empty⟩

theorem checked4494 : row4494.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22646619/10000000), (18337877/10000000), (44345501/10000000)⟩],
    .empty⟩

theorem checked4495 : row4495.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2814409/1250000), (9060959/5000000), (21970899/5000000)⟩],
    .empty⟩

theorem checked4496 : row4496.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(349171/156250), (8940809/5000000), (43516059/10000000)⟩],
    .empty⟩

theorem checked4497 : row4497.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22207277/10000000), (8833289/5000000), (8621561/2000000)⟩],
    .empty⟩

theorem checked4498 : row4498.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22061213/10000000), (17450217/10000000), (5336993/1250000)⟩],
    .empty⟩

theorem checked4499 : row4499.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(876539/400000), (17236041/10000000), (42283331/10000000)⟩],
    .empty⟩

theorem checked4500 : row4500.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21761891/10000000), (136179/80000), (41868671/10000000)⟩],
    .empty⟩

theorem checked4501 : row4501.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4320903/2000000), (4201933/2500000), (41450807/10000000)⟩],
    .empty⟩

theorem checked4502 : row4502.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21445627/10000000), (3319049/2000000), (5129039/1250000)⟩],
    .empty⟩

theorem checked4503 : row4503.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2125323/1000000), (8180651/5000000), (10148503/2500000)⟩],
    .empty⟩

theorem checked4504 : row4504.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4217181/2000000), (16150451/10000000), (40169139/10000000)⟩],
    .empty⟩

theorem checked4505 : row4505.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(165319/80000), (15939129/10000000), (7868221/2000000)⟩],
    .empty⟩

theorem checked4506 : row4506.check Seed.band10.val.rho (Seed.band10.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2526199/1250000), (7854447/5000000), (2405067/625000)⟩],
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

end Sharp.Seventeen.Projection

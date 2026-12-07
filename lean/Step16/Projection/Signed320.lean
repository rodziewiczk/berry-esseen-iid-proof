module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12588469/5000000), (1774481/1000000), (46001113/10000000)⟩],
    .empty⟩

theorem checked4480 : row4480.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6266851/2500000), (17683309/10000000), (22865121/5000000)⟩],
    .empty⟩

theorem checked4481 : row4481.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2495951/1000000), (8786097/5000000), (45460539/10000000)⟩],
    .empty⟩

theorem checked4482 : row4482.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24883403/10000000), (8730531/5000000), (11302233/2500000)⟩],
    .empty⟩

theorem checked4483 : row4483.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6193117/2500000), (17326803/10000000), (5617251/1250000)⟩],
    .empty⟩

theorem checked4484 : row4484.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(192636/78125), (17190927/10000000), (22332507/5000000)⟩],
    .empty⟩

theorem checked4485 : row4485.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12288229/5000000), (17079981/10000000), (11102849/2500000)⟩],
    .empty⟩

theorem checked4486 : row4486.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12230659/5000000), (16946487/10000000), (44138843/10000000)⟩],
    .empty⟩

theorem checked4487 : row4487.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3042799/1250000), (3362319/2000000), (43864411/10000000)⟩],
    .empty⟩

theorem checked4488 : row4488.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(968991/400000), (8339409/5000000), (43590953/10000000)⟩],
    .empty⟩

theorem checked4489 : row4489.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6034447/2500000), (8284151/5000000), (43334901/10000000)⟩],
    .empty⟩

theorem checked4490 : row4490.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11945449/5000000), (1027253/625000), (2679473/625000)⟩],
    .empty⟩

theorem checked4491 : row4491.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23613557/10000000), (16302609/10000000), (4236451/1000000)⟩],
    .empty⟩

theorem checked4492 : row4492.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23335443/10000000), (323423/200000), (1046333/250000)⟩],
    .empty⟩

theorem checked4493 : row4493.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed320 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4480, checked4480⟩
  | ⟨1, _⟩ => ⟨row4481, checked4481⟩
  | ⟨2, _⟩ => ⟨row4482, checked4482⟩
  | ⟨3, _⟩ => ⟨row4483, checked4483⟩
  | ⟨4, _⟩ => ⟨row4484, checked4484⟩
  | ⟨5, _⟩ => ⟨row4485, checked4485⟩
  | ⟨6, _⟩ => ⟨row4486, checked4486⟩
  | ⟨7, _⟩ => ⟨row4487, checked4487⟩
  | ⟨8, _⟩ => ⟨row4488, checked4488⟩
  | ⟨9, _⟩ => ⟨row4489, checked4489⟩
  | ⟨10, _⟩ => ⟨row4490, checked4490⟩
  | ⟨11, _⟩ => ⟨row4491, checked4491⟩
  | ⟨12, _⟩ => ⟨row4492, checked4492⟩
  | ⟨13, _⟩ => ⟨row4493, checked4493⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

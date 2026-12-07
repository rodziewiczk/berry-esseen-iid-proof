module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22023761/10000000), (2185687/1250000), (45779269/10000000)⟩],
    .empty⟩

theorem checked4480 : row4480.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21931609/10000000), (17429699/10000000), (45513461/10000000)⟩],
    .empty⟩

theorem checked4481 : row4481.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21839879/10000000), (8661843/5000000), (45248127/10000000)⟩],
    .empty⟩

theorem checked4482 : row4482.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10886331/5000000), (17214829/10000000), (8999719/2000000)⟩],
    .empty⟩

theorem checked4483 : row4483.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21678177/10000000), (17085491/10000000), (22365957/5000000)⟩],
    .empty⟩

theorem checked4484 : row4484.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2158091/1000000), (8477587/5000000), (5557959/1250000)⟩],
    .empty⟩

theorem checked4485 : row4485.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21509369/10000000), (8423187/5000000), (44211981/10000000)⟩],
    .empty⟩

theorem checked4486 : row4486.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10705527/5000000), (8358803/5000000), (10985871/2500000)⟩],
    .empty⟩

theorem checked4487 : row4487.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21310197/10000000), (16588031/10000000), (43673579/10000000)⟩],
    .empty⟩

theorem checked4488 : row4488.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5302399/2500000), (16459837/10000000), (21702021/5000000)⟩],
    .empty⟩

theorem checked4489 : row4489.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4226533/2000000), (8175651/5000000), (10787433/2500000)⟩],
    .empty⟩

theorem checked4490 : row4490.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20913161/10000000), (16223519/10000000), (42682833/10000000)⟩],
    .empty⟩

theorem checked4491 : row4491.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5168219/2500000), (8047547/5000000), (42181789/10000000)⟩],
    .empty⟩

theorem checked4492 : row4492.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20431041/10000000), (15967969/10000000), (20838017/5000000)⟩],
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

end Sharp.Eighteen.Projection

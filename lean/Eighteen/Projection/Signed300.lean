module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2303809/2500000), (2499457/1250000), (6065217/2500000)⟩],
    .empty⟩

theorem checked4200 : row4200.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9367263/10000000), (9753461/5000000), (24384187/10000000)⟩],
    .empty⟩

theorem checked4201 : row4201.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1905201/2000000), (1898713/1000000), (12235379/5000000)⟩],
    .empty⟩

theorem checked4202 : row4202.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9634999/10000000), (9216613/5000000), (24476127/10000000)⟩],
    .empty⟩

theorem checked4203 : row4203.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4846577/5000000), (17846787/10000000), (6101061/2500000)⟩],
    .empty⟩

theorem checked4204 : row4204.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(60967/62500), (17281431/10000000), (4860689/2000000)⟩],
    .empty⟩

theorem checked4205 : row4205.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4895881/5000000), (16712173/10000000), (6038343/2500000)⟩],
    .empty⟩

theorem checked4206 : row4206.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1954937/2000000), (3222473/2000000), (2991649/1250000)⟩],
    .empty⟩

theorem checked4207 : row4207.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(973541/1000000), (3104579/2000000), (23671087/10000000)⟩],
    .empty⟩

theorem checked4208 : row4208.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(604507/625000), (14943953/10000000), (2336763/1000000)⟩],
    .empty⟩

theorem checked4209 : row4209.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4791733/5000000), (7183463/5000000), (11511827/5000000)⟩],
    .empty⟩

theorem checked4210 : row4210.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(148669/156250), (13864457/10000000), (284489/125000)⟩],
    .empty⟩

theorem checked4211 : row4211.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9516733/10000000), (13507979/10000000), (11379647/5000000)⟩],
    .empty⟩

theorem checked4212 : row4212.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(119/128), (13111457/10000000), (22325053/10000000)⟩],
    .empty⟩

theorem checked4213 : row4213.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed300 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4200, checked4200⟩
  | ⟨1, _⟩ => ⟨row4201, checked4201⟩
  | ⟨2, _⟩ => ⟨row4202, checked4202⟩
  | ⟨3, _⟩ => ⟨row4203, checked4203⟩
  | ⟨4, _⟩ => ⟨row4204, checked4204⟩
  | ⟨5, _⟩ => ⟨row4205, checked4205⟩
  | ⟨6, _⟩ => ⟨row4206, checked4206⟩
  | ⟨7, _⟩ => ⟨row4207, checked4207⟩
  | ⟨8, _⟩ => ⟨row4208, checked4208⟩
  | ⟨9, _⟩ => ⟨row4209, checked4209⟩
  | ⟨10, _⟩ => ⟨row4210, checked4210⟩
  | ⟨11, _⟩ => ⟨row4211, checked4211⟩
  | ⟨12, _⟩ => ⟨row4212, checked4212⟩
  | ⟨13, _⟩ => ⟨row4213, checked4213⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

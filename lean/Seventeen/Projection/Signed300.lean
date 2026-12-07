module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(496177/500000), (20148617/10000000), (76281/31250)⟩],
    .empty⟩

theorem checked4200 : row4200.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5046063/5000000), (9824989/5000000), (24547269/10000000)⟩],
    .empty⟩

theorem checked4201 : row4201.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5135253/5000000), (4782799/2500000), (24649959/10000000)⟩],
    .empty⟩

theorem checked4202 : row4202.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1299361/1250000), (9288439/5000000), (12335363/5000000)⟩],
    .empty⟩

theorem checked4203 : row4203.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5247549/5000000), (18016243/10000000), (24637481/10000000)⟩],
    .empty⟩

theorem checked4204 : row4204.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(42281/40000), (3490107/2000000), (767277/312500)⟩],
    .empty⟩

theorem checked4205 : row4205.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1323589/1250000), (3370701/2000000), (24396157/10000000)⟩],
    .empty⟩

theorem checked4206 : row4206.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10578719/10000000), (8125809/5000000), (24191751/10000000)⟩],
    .empty⟩

theorem checked4207 : row4207.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5288251/5000000), (15681957/10000000), (5992177/2500000)⟩],
    .empty⟩

theorem checked4208 : row4208.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10518087/10000000), (3020259/2000000), (1480111/625000)⟩],
    .empty⟩

theorem checked4209 : row4209.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2086969/2000000), (14524347/10000000), (4671227/2000000)⟩],
    .empty⟩

theorem checked4210 : row4210.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10368509/10000000), (2803613/2000000), (11553977/5000000)⟩],
    .empty⟩

theorem checked4211 : row4211.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5189453/5000000), (6829377/5000000), (23129173/10000000)⟩],
    .empty⟩

theorem checked4212 : row4212.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4213 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5079673/5000000), (13261237/10000000), (5682921/2500000)⟩],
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

end Sharp.Seventeen.Projection

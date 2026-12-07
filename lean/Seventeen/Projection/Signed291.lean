module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18978077/10000000), (9631973/5000000), (39846183/10000000)⟩],
    .empty⟩

theorem checked4074 : row4074.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18877207/10000000), (9467127/5000000), (9850177/2500000)⟩],
    .empty⟩

theorem checked4075 : row4075.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9382723/5000000), (9293399/5000000), (4868157/1250000)⟩],
    .empty⟩

theorem checked4076 : row4076.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4077 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9320281/5000000), (18237891/10000000), (19239323/5000000)⟩],
    .empty⟩

theorem checked4077 : row4077.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(230951/125000), (1786553/1000000), (18992023/5000000)⟩],
    .empty⟩

theorem checked4078 : row4078.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2291731/1250000), (3506493/2000000), (46877/12500)⟩],
    .empty⟩

theorem checked4079 : row4079.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18151117/10000000), (17176579/10000000), (36991031/10000000)⟩],
    .empty⟩

theorem checked4080 : row4080.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17990419/10000000), (16846581/10000000), (18246367/5000000)⟩],
    .empty⟩

theorem checked4081 : row4081.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8895443/5000000), (16494187/10000000), (35967727/10000000)⟩],
    .empty⟩

theorem checked4082 : row4082.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17613251/10000000), (16167123/10000000), (35455119/10000000)⟩],
    .empty⟩

theorem checked4083 : row4083.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2174807/1250000), (15818909/10000000), (54558/15625)⟩],
    .empty⟩

theorem checked4084 : row4084.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8588471/5000000), (7736659/5000000), (6874667/2000000)⟩],
    .empty⟩

theorem checked4085 : row4085.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16797753/10000000), (15152127/10000000), (33528571/10000000)⟩],
    .empty⟩

theorem checked4086 : row4086.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101517/62500), (2962341/2000000), (6479813/2000000)⟩],
    .empty⟩

theorem checked4087 : row4087.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed291 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4074, checked4074⟩
  | ⟨1, _⟩ => ⟨row4075, checked4075⟩
  | ⟨2, _⟩ => ⟨row4076, checked4076⟩
  | ⟨3, _⟩ => ⟨row4077, checked4077⟩
  | ⟨4, _⟩ => ⟨row4078, checked4078⟩
  | ⟨5, _⟩ => ⟨row4079, checked4079⟩
  | ⟨6, _⟩ => ⟨row4080, checked4080⟩
  | ⟨7, _⟩ => ⟨row4081, checked4081⟩
  | ⟨8, _⟩ => ⟨row4082, checked4082⟩
  | ⟨9, _⟩ => ⟨row4083, checked4083⟩
  | ⟨10, _⟩ => ⟨row4084, checked4084⟩
  | ⟨11, _⟩ => ⟨row4085, checked4085⟩
  | ⟨12, _⟩ => ⟨row4086, checked4086⟩
  | ⟨13, _⟩ => ⟨row4087, checked4087⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

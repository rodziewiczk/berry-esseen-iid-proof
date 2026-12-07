module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4441437/2500000), (19132889/10000000), (2483893/625000)⟩],
    .empty⟩

theorem checked4074 : row4074.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(176717/100000), (3761113/2000000), (9824613/2500000)⟩],
    .empty⟩

theorem checked4075 : row4075.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1097961/625000), (18460449/10000000), (2427787/625000)⟩],
    .empty⟩

theorem checked4076 : row4076.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4077 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8725571/5000000), (18114261/10000000), (38379843/10000000)⟩],
    .empty⟩

theorem checked4077 : row4077.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3459847/2000000), (709977/400000), (37888159/10000000)⟩],
    .empty⟩

theorem checked4078 : row4078.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17166157/10000000), (3483873/2000000), (18703579/5000000)⟩],
    .empty⟩

theorem checked4079 : row4079.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4249237/2500000), (17067229/10000000), (7379871/2000000)⟩],
    .empty⟩

theorem checked4080 : row4080.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1052903/625000), (8369659/5000000), (36402417/10000000)⟩],
    .empty⟩

theorem checked4081 : row4081.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(260333/156250), (16390551/10000000), (17940021/5000000)⟩],
    .empty⟩

theorem checked4082 : row4082.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16494841/10000000), (8032763/5000000), (35368717/10000000)⟩],
    .empty⟩

theorem checked4083 : row4083.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16295241/10000000), (7860413/5000000), (34833229/10000000)⟩],
    .empty⟩

theorem checked4084 : row4084.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16089243/10000000), (961167/625000), (17145941/5000000)⟩],
    .empty⟩

theorem checked4085 : row4085.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15732653/10000000), (15059449/10000000), (16723953/5000000)⟩],
    .empty⟩

theorem checked4086 : row4086.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15212013/10000000), (14722361/10000000), (8080009/2500000)⟩],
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

end Sharp.Eighteen.Projection

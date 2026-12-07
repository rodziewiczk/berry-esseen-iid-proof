module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22002829/10000000), (9801553/5000000), (20057909/5000000)⟩],
    .empty⟩

theorem checked4074 : row4074.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10942371/5000000), (19267493/10000000), (1239569/312500)⟩],
    .empty⟩

theorem checked4075 : row4075.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4350857/2000000), (9457093/5000000), (39206749/10000000)⟩],
    .empty⟩

theorem checked4076 : row4076.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4077 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21607343/10000000), (4639597/2500000), (2420961/625000)⟩,
     ⟨(3639081/2500000), (14100887/10000000), (12459053/5000000)⟩],
    .empty⟩

theorem checked4077 : row4077.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10705143/5000000), (3635173/2000000), (9558349/2500000)⟩,
     ⟨(7273939/5000000), (6910279/5000000), (24702497/10000000)⟩],
    .empty⟩

theorem checked4078 : row4078.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1327827/625000), (8913147/5000000), (9436829/2500000)⟩,
     ⟨(14460031/10000000), (6774269/5000000), (24329887/10000000)⟩],
    .empty⟩

theorem checked4079 : row4079.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21027691/10000000), (698439/400000), (37229743/10000000)⟩,
     ⟨(7177031/5000000), (3317763/2500000), (11964453/5000000)⟩],
    .empty⟩

theorem checked4080 : row4080.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20841657/10000000), (8562877/5000000), (36728033/10000000)⟩,
     ⟨(14252287/10000000), (13001831/10000000), (941739/400000)⟩],
    .empty⟩

theorem checked4081 : row4081.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(82421/40000), (16764219/10000000), (18098179/5000000)⟩,
     ⟨(1766699/1250000), (3182003/2500000), (23131853/10000000)⟩],
    .empty⟩

theorem checked4082 : row4082.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20399953/10000000), (1027003/625000), (8920133/2500000)⟩,
     ⟨(14017891/10000000), (6230721/5000000), (2841813/1250000)⟩],
    .empty⟩

theorem checked4083 : row4083.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4029281/2000000), (8037483/5000000), (35136169/10000000)⟩,
     ⟨(2783197/2000000), (12192961/10000000), (5592677/2500000)⟩],
    .empty⟩

theorem checked4084 : row4084.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(99427/50000), (7860347/5000000), (34586203/10000000)⟩,
     ⟨(6910689/5000000), (2981529/2500000), (22031903/10000000)⟩],
    .empty⟩

theorem checked4085 : row4085.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19450979/10000000), (15394569/10000000), (33739511/10000000)⟩,
     ⟨(13583607/10000000), (11634581/10000000), (10693039/5000000)⟩],
    .empty⟩

theorem checked4086 : row4086.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(376111/200000), (15042079/10000000), (6520563/2000000)⟩],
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

end Sharp.Step15.Projection

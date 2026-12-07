module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2391507/2000000), (21232259/10000000), (25930351/10000000)⟩],
    .empty⟩

theorem checked4648 : row4648.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12205557/10000000), (5173019/2500000), (3260049/1250000)⟩],
    .empty⟩

theorem checked4649 : row4649.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12387507/10000000), (20092497/10000000), (5227173/2000000)⟩],
    .empty⟩

theorem checked4650 : row4650.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12538803/10000000), (1948493/1000000), (26127433/10000000)⟩],
    .empty⟩

theorem checked4651 : row4651.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12657941/10000000), (4717711/2500000), (1302923/500000)⟩],
    .empty⟩

theorem checked4652 : row4652.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12743911/10000000), (18251677/10000000), (3241529/1250000)⟩],
    .empty⟩

theorem checked4653 : row4653.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12758677/10000000), (17599813/10000000), (6431851/2500000)⟩],
    .empty⟩

theorem checked4654 : row4654.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12734983/10000000), (3388447/2000000), (5093827/2000000)⟩],
    .empty⟩

theorem checked4655 : row4655.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12682771/10000000), (3257573/2000000), (2516659/1000000)⟩],
    .empty⟩

theorem checked4656 : row4656.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6296631/5000000), (3130337/2000000), (24816449/10000000)⟩],
    .empty⟩

theorem checked4657 : row4657.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2495293/2000000), (7513303/5000000), (3053427/1250000)⟩],
    .empty⟩

theorem checked4658 : row4658.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(775487/625000), (14516619/10000000), (2420967/1000000)⟩,
     ⟨(1463067/2000000), (8759909/10000000), (7002219/5000000)⟩],
    .empty⟩

theorem checked4659 : row4659.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4660 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12364109/10000000), (7046513/5000000), (24177551/10000000)⟩],
    .empty⟩

theorem checked4660 : row4660.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4661 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12075857/10000000), (13656037/10000000), (11859489/5000000)⟩],
    .empty⟩

theorem checked4661 : row4661.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed332 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4648, checked4648⟩
  | ⟨1, _⟩ => ⟨row4649, checked4649⟩
  | ⟨2, _⟩ => ⟨row4650, checked4650⟩
  | ⟨3, _⟩ => ⟨row4651, checked4651⟩
  | ⟨4, _⟩ => ⟨row4652, checked4652⟩
  | ⟨5, _⟩ => ⟨row4653, checked4653⟩
  | ⟨6, _⟩ => ⟨row4654, checked4654⟩
  | ⟨7, _⟩ => ⟨row4655, checked4655⟩
  | ⟨8, _⟩ => ⟨row4656, checked4656⟩
  | ⟨9, _⟩ => ⟨row4657, checked4657⟩
  | ⟨10, _⟩ => ⟨row4658, checked4658⟩
  | ⟨11, _⟩ => ⟨row4659, checked4659⟩
  | ⟨12, _⟩ => ⟨row4660, checked4660⟩
  | ⟨13, _⟩ => ⟨row4661, checked4661⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

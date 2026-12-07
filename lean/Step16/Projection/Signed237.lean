module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197161/250000), (18642291/10000000), (5141639/2500000)⟩],
    .empty⟩

theorem checked3318 : row3318.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2001319/2500000), (730861/400000), (1036467/500000)⟩],
    .empty⟩

theorem checked3319 : row3319.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8111781/10000000), (556181/312500), (1042409/500000)⟩],
    .empty⟩

theorem checked3320 : row3320.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2059117/2500000), (346977/200000), (20951897/10000000)⟩],
    .empty⟩

theorem checked3321 : row3321.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4157309/5000000), (16865567/10000000), (10493299/5000000)⟩],
    .empty⟩

theorem checked3322 : row3322.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(65447/78125), (4094679/2500000), (10490821/5000000)⟩],
    .empty⟩

theorem checked3323 : row3323.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(41959/50000), (15859157/10000000), (20912097/10000000)⟩],
    .empty⟩

theorem checked3324 : row3324.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(421079/500000), (960469/625000), (20832573/10000000)⟩],
    .empty⟩

theorem checked3325 : row3325.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2100151/2500000), (14842663/10000000), (2069021/1000000)⟩],
    .empty⟩

theorem checked3326 : row3326.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8396491/10000000), (14357069/10000000), (2567743/1250000)⟩],
    .empty⟩

theorem checked3327 : row3327.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8384109/10000000), (6953393/5000000), (5096041/2500000)⟩],
    .empty⟩

theorem checked3328 : row3328.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1685263/2000000), (2721689/2000000), (10241191/5000000)⟩],
    .empty⟩

theorem checked3329 : row3329.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3330 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(52841/62500), (1329899/1000000), (10273327/5000000)⟩],
    .empty⟩

theorem checked3330 : row3330.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3331 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8350957/10000000), (12977547/10000000), (812773/400000)⟩],
    .empty⟩

theorem checked3331 : row3331.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed237 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3318, checked3318⟩
  | ⟨1, _⟩ => ⟨row3319, checked3319⟩
  | ⟨2, _⟩ => ⟨row3320, checked3320⟩
  | ⟨3, _⟩ => ⟨row3321, checked3321⟩
  | ⟨4, _⟩ => ⟨row3322, checked3322⟩
  | ⟨5, _⟩ => ⟨row3323, checked3323⟩
  | ⟨6, _⟩ => ⟨row3324, checked3324⟩
  | ⟨7, _⟩ => ⟨row3325, checked3325⟩
  | ⟨8, _⟩ => ⟨row3326, checked3326⟩
  | ⟨9, _⟩ => ⟨row3327, checked3327⟩
  | ⟨10, _⟩ => ⟨row3328, checked3328⟩
  | ⟨11, _⟩ => ⟨row3329, checked3329⟩
  | ⟨12, _⟩ => ⟨row3330, checked3330⟩
  | ⟨13, _⟩ => ⟨row3331, checked3331⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

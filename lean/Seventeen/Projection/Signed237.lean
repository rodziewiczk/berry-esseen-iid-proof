module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7267927/10000000), (18485571/10000000), (20416079/10000000)⟩],
    .empty⟩

theorem checked3318 : row3318.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7379609/10000000), (9057813/5000000), (20581451/10000000)⟩],
    .empty⟩

theorem checked3319 : row3319.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1495937/2000000), (17642357/10000000), (20702711/10000000)⟩],
    .empty⟩

theorem checked3320 : row3320.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7594879/10000000), (687687/400000), (2080711/1000000)⟩],
    .empty⟩

theorem checked3321 : row3321.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(766829/1000000), (4177321/2500000), (10421963/5000000)⟩],
    .empty⟩

theorem checked3322 : row3322.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1931771/2500000), (16222797/10000000), (651279/312500)⟩],
    .empty⟩

theorem checked3323 : row3323.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3871359/5000000), (15705223/10000000), (2077471/1000000)⟩],
    .empty⟩

theorem checked3324 : row3324.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7770681/10000000), (15213891/10000000), (161694/78125)⟩],
    .empty⟩

theorem checked3325 : row3325.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7753369/10000000), (1836431/1250000), (10278929/5000000)⟩],
    .empty⟩

theorem checked3326 : row3326.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1549901/2000000), (3552907/2500000), (5102737/2500000)⟩],
    .empty⟩

theorem checked3327 : row3327.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1547921/2000000), (68817/50000), (10127931/5000000)⟩],
    .empty⟩

theorem checked3328 : row3328.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7781411/10000000), (6733299/5000000), (20356337/10000000)⟩],
    .empty⟩

theorem checked3329 : row3329.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7809649/10000000), (13158311/10000000), (4084477/2000000)⟩],
    .empty⟩

theorem checked3330 : row3330.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3331 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3857009/5000000), (12838093/10000000), (4039183/2000000)⟩],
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

end Sharp.Seventeen.Projection

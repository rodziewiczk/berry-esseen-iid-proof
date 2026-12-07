module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2155847/2500000), (9414427/5000000), (2593229/1250000)⟩],
    .empty⟩

theorem checked3318 : row3318.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4375181/5000000), (9228549/5000000), (10452781/5000000)⟩],
    .empty⟩

theorem checked3319 : row3319.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4432091/5000000), (17982793/10000000), (10510773/5000000)⟩],
    .empty⟩

theorem checked3320 : row3320.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2250013/2500000), (701409/400000), (10562201/5000000)⟩],
    .empty⟩

theorem checked3321 : row3321.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9083597/10000000), (8525727/5000000), (21156609/10000000)⟩],
    .empty⟩

theorem checked3322 : row3322.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4575263/5000000), (16564151/10000000), (21149343/10000000)⟩],
    .empty⟩

theorem checked3323 : row3323.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9163541/10000000), (2005287/1250000), (5268981/2500000)⟩],
    .empty⟩

theorem checked3324 : row3324.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9195391/10000000), (15550243/10000000), (20994457/10000000)⟩],
    .empty⟩

theorem checked3325 : row3325.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9169723/10000000), (117364/78125), (5212029/2500000)⟩],
    .empty⟩

theorem checked3326 : row3326.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4582663/5000000), (726511/500000), (20698249/10000000)⟩],
    .empty⟩

theorem checked3327 : row3327.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9149777/10000000), (14077563/10000000), (5134333/2500000)⟩,
     ⟨(5292767/10000000), (8047289/10000000), (2341161/2000000)⟩],
    .empty⟩

theorem checked3328 : row3328.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9191957/10000000), (13777429/10000000), (20632903/10000000)⟩,
     ⟨(1061899/2000000), (3911559/5000000), (11631427/10000000)⟩],
    .empty⟩

theorem checked3329 : row3329.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3330 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4609937/5000000), (13466649/10000000), (20695123/10000000)⟩],
    .empty⟩

theorem checked3330 : row3330.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3331 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9106859/10000000), (6571909/5000000), (20466821/10000000)⟩],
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

end Sharp.Step15.Projection

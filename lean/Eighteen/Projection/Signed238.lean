module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3001359/5000000), (893793/500000), (9320211/5000000)⟩],
    .empty⟩

theorem checked3332 : row3332.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3055121/5000000), (17713487/10000000), (18866179/10000000)⟩],
    .empty⟩

theorem checked3333 : row3333.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1246671/2000000), (8637661/5000000), (9536421/5000000)⟩],
    .empty⟩

theorem checked3334 : row3334.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3160939/5000000), (16803921/10000000), (9604863/5000000)⟩],
    .empty⟩

theorem checked3335 : row3335.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6424787/10000000), (16355469/10000000), (19330403/10000000)⟩],
    .empty⟩

theorem checked3336 : row3336.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3244739/5000000), (3968489/2500000), (3876657/2000000)⟩],
    .empty⟩

theorem checked3337 : row3337.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1308197/2000000), (123109/80000), (19396391/10000000)⟩],
    .empty⟩

theorem checked3338 : row3338.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3289359/5000000), (7450151/5000000), (4842779/2500000)⟩],
    .empty⟩

theorem checked3339 : row3339.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1315297/2000000), (2876899/2000000), (4820991/2500000)⟩],
    .empty⟩

theorem checked3340 : row3340.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(41501/62500), (3501767/2500000), (19301917/10000000)⟩],
    .empty⟩

theorem checked3341 : row3341.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(670791/1000000), (6861953/5000000), (4868997/2500000)⟩],
    .empty⟩

theorem checked3342 : row3342.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6786317/10000000), (13451891/10000000), (19636533/10000000)⟩],
    .empty⟩

theorem checked3343 : row3343.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6825267/10000000), (13138503/10000000), (4934031/2500000)⟩],
    .empty⟩

theorem checked3344 : row3344.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6739491/10000000), (512537/400000), (9755707/5000000)⟩],
    .empty⟩

theorem checked3345 : row3345.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed238 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3332, checked3332⟩
  | ⟨1, _⟩ => ⟨row3333, checked3333⟩
  | ⟨2, _⟩ => ⟨row3334, checked3334⟩
  | ⟨3, _⟩ => ⟨row3335, checked3335⟩
  | ⟨4, _⟩ => ⟨row3336, checked3336⟩
  | ⟨5, _⟩ => ⟨row3337, checked3337⟩
  | ⟨6, _⟩ => ⟨row3338, checked3338⟩
  | ⟨7, _⟩ => ⟨row3339, checked3339⟩
  | ⟨8, _⟩ => ⟨row3340, checked3340⟩
  | ⟨9, _⟩ => ⟨row3341, checked3341⟩
  | ⟨10, _⟩ => ⟨row3342, checked3342⟩
  | ⟨11, _⟩ => ⟨row3343, checked3343⟩
  | ⟨12, _⟩ => ⟨row3344, checked3344⟩
  | ⟨13, _⟩ => ⟨row3345, checked3345⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

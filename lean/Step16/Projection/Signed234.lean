module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10305537/10000000), (19052811/10000000), (2507133/1000000)⟩],
    .empty⟩

theorem checked3276 : row3276.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(647601/625000), (18604137/10000000), (25030537/10000000)⟩],
    .empty⟩

theorem checked3277 : row3277.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10433201/10000000), (4535921/2500000), (4995531/2000000)⟩],
    .empty⟩

theorem checked3278 : row3278.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10487729/10000000), (17680223/10000000), (24888067/10000000)⟩],
    .empty⟩

theorem checked3279 : row3279.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2098613/2000000), (17185493/10000000), (38654/15625)⟩],
    .empty⟩

theorem checked3280 : row3280.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10512703/10000000), (16718099/10000000), (24580581/10000000)⟩],
    .empty⟩

theorem checked3281 : row3281.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10480937/10000000), (3243799/2000000), (2436461/1000000)⟩],
    .empty⟩

theorem checked3282 : row3282.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5217149/5000000), (15721921/10000000), (24120411/10000000)⟩],
    .empty⟩

theorem checked3283 : row3283.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5184307/5000000), (1522539/1000000), (11922991/5000000)⟩],
    .empty⟩

theorem checked3284 : row3284.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5144201/5000000), (2949523/2000000), (23545837/10000000)⟩],
    .empty⟩

theorem checked3285 : row3285.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10191997/10000000), (7135543/5000000), (5804917/2500000)⟩],
    .empty⟩

theorem checked3286 : row3286.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10048029/10000000), (13768519/10000000), (22844717/10000000)⟩],
    .empty⟩

theorem checked3287 : row3287.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9904193/10000000), (13281751/10000000), (280721/125000)⟩],
    .empty⟩

theorem checked3288 : row3288.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4776991/5000000), (12791177/10000000), (10826259/5000000)⟩],
    .empty⟩

theorem checked3289 : row3289.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed234 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3276, checked3276⟩
  | ⟨1, _⟩ => ⟨row3277, checked3277⟩
  | ⟨2, _⟩ => ⟨row3278, checked3278⟩
  | ⟨3, _⟩ => ⟨row3279, checked3279⟩
  | ⟨4, _⟩ => ⟨row3280, checked3280⟩
  | ⟨5, _⟩ => ⟨row3281, checked3281⟩
  | ⟨6, _⟩ => ⟨row3282, checked3282⟩
  | ⟨7, _⟩ => ⟨row3283, checked3283⟩
  | ⟨8, _⟩ => ⟨row3284, checked3284⟩
  | ⟨9, _⟩ => ⟨row3285, checked3285⟩
  | ⟨10, _⟩ => ⟨row3286, checked3286⟩
  | ⟨11, _⟩ => ⟨row3287, checked3287⟩
  | ⟨12, _⟩ => ⟨row3288, checked3288⟩
  | ⟨13, _⟩ => ⟨row3289, checked3289⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

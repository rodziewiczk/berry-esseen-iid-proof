module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9526971/10000000), (19079601/10000000), (5911921/2500000)⟩],
    .empty⟩

theorem checked3290 : row3290.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9630691/10000000), (18650713/10000000), (473917/200000)⟩],
    .empty⟩

theorem checked3291 : row3291.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(303719/312500), (18172131/10000000), (23703767/10000000)⟩],
    .empty⟩

theorem checked3292 : row3292.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4879547/5000000), (17661107/10000000), (5911781/2500000)⟩],
    .empty⟩

theorem checked3293 : row3293.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(153353/156250), (8588647/5000000), (11789821/5000000)⟩],
    .empty⟩

theorem checked3294 : row3294.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4926517/5000000), (3338371/2000000), (11738319/5000000)⟩],
    .empty⟩

theorem checked3295 : row3295.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4921187/5000000), (16176373/10000000), (2914343/1250000)⟩],
    .empty⟩

theorem checked3296 : row3296.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9812331/10000000), (15658779/10000000), (4623837/2000000)⟩],
    .empty⟩

theorem checked3297 : row3297.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(610473/625000), (946497/625000), (22894937/10000000)⟩],
    .empty⟩

theorem checked3298 : row3298.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2434249/2500000), (1834051/1250000), (22665403/10000000)⟩],
    .empty⟩

theorem checked3299 : row3299.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2406433/2500000), (7074627/5000000), (11179361/5000000)⟩],
    .empty⟩

theorem checked3300 : row3300.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4765727/5000000), (6828727/5000000), (5512741/2500000)⟩],
    .empty⟩

theorem checked3301 : row3301.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3302 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4709403/5000000), (13170167/10000000), (10857967/5000000)⟩],
    .empty⟩

theorem checked3302 : row3302.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3303 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4611631/5000000), (12796791/10000000), (1060229/500000)⟩],
    .empty⟩

theorem checked3303 : row3303.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed235 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3290, checked3290⟩
  | ⟨1, _⟩ => ⟨row3291, checked3291⟩
  | ⟨2, _⟩ => ⟨row3292, checked3292⟩
  | ⟨3, _⟩ => ⟨row3293, checked3293⟩
  | ⟨4, _⟩ => ⟨row3294, checked3294⟩
  | ⟨5, _⟩ => ⟨row3295, checked3295⟩
  | ⟨6, _⟩ => ⟨row3296, checked3296⟩
  | ⟨7, _⟩ => ⟨row3297, checked3297⟩
  | ⟨8, _⟩ => ⟨row3298, checked3298⟩
  | ⟨9, _⟩ => ⟨row3299, checked3299⟩
  | ⟨10, _⟩ => ⟨row3300, checked3300⟩
  | ⟨11, _⟩ => ⟨row3301, checked3301⟩
  | ⟨12, _⟩ => ⟨row3302, checked3302⟩
  | ⟨13, _⟩ => ⟨row3303, checked3303⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

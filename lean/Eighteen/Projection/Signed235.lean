module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(511447/625000), (3756287/2000000), (2336739/1000000)⟩],
    .empty⟩

theorem checked3290 : row3290.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4134871/5000000), (18361367/10000000), (5851427/2500000)⟩],
    .empty⟩

theorem checked3291 : row3291.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8317199/10000000), (1785737/1000000), (23379539/10000000)⟩],
    .empty⟩

theorem checked3292 : row3292.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2093719/2500000), (17376757/10000000), (1166881/500000)⟩],
    .empty⟩

theorem checked3293 : row3293.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4208683/5000000), (1055861/625000), (4651577/2000000)⟩],
    .empty⟩

theorem checked3294 : row3294.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(420981/500000), (16383053/10000000), (5779883/2500000)⟩],
    .empty⟩

theorem checked3295 : row3295.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1053881/1250000), (15897461/10000000), (22969227/10000000)⟩],
    .empty⟩

theorem checked3296 : row3296.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(420053/500000), (615377/400000), (2276287/1000000)⟩],
    .empty⟩

theorem checked3297 : row3297.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261157/312500), (7439687/5000000), (2815819/1250000)⟩],
    .empty⟩

theorem checked3298 : row3298.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8296813/10000000), (14386621/10000000), (22259581/10000000)⟩],
    .empty⟩

theorem checked3299 : row3299.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(411149/500000), (2779273/2000000), (10982649/5000000)⟩],
    .empty⟩

theorem checked3300 : row3300.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2033709/2500000), (6704081/5000000), (21644051/10000000)⟩],
    .empty⟩

theorem checked3301 : row3301.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(250269/312500), (403191/312500), (425519/200000)⟩],
    .empty⟩

theorem checked3302 : row3302.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7823141/10000000), (626371/500000), (10366151/5000000)⟩],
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

end Sharp.Eighteen.Projection

module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2595591/2500000), (19266871/10000000), (11909889/5000000)⟩],
    .empty⟩

theorem checked3290 : row3290.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(419733/400000), (9418513/5000000), (2386539/1000000)⟩],
    .empty⟩

theorem checked3291 : row3291.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2117569/2000000), (3671533/2000000), (1491933/625000)⟩],
    .empty⟩

theorem checked3292 : row3292.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(664263/625000), (2230499/1250000), (23810321/10000000)⟩],
    .empty⟩

theorem checked3293 : row3293.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5343839/5000000), (867973/500000), (4748161/2000000)⟩],
    .empty⟩

theorem checked3294 : row3294.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5364459/5000000), (3374663/2000000), (23635917/10000000)⟩],
    .empty⟩

theorem checked3295 : row3295.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2678769/2500000), (1635527/1000000), (11735299/5000000)⟩],
    .empty⟩

theorem checked3296 : row3296.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10679847/10000000), (15834579/10000000), (23271311/10000000)⟩],
    .empty⟩

theorem checked3297 : row3297.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(664349/625000), (3829307/2500000), (5760997/2500000)⟩],
    .empty⟩

theorem checked3298 : row3298.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5298507/5000000), (1854851/1250000), (712911/312500)⟩,
     ⟨(407011/625000), (9013557/10000000), (13446127/10000000)⟩],
    .empty⟩

theorem checked3299 : row3299.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2094503/2000000), (14310903/10000000), (5625411/2500000)⟩,
     ⟨(805157/1250000), (1087133/1250000), (13221867/10000000)⟩],
    .empty⟩

theorem checked3300 : row3300.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296167/1250000), (431769/312500), (11095631/5000000)⟩,
     ⟨(1591079/2500000), (1676903/2000000), (6492273/5000000)⟩],
    .empty⟩

theorem checked3301 : row3301.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3302 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5119567/5000000), (6660377/5000000), (873941/400000)⟩],
    .empty⟩

theorem checked3302 : row3302.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3303 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10029357/10000000), (1294623/1000000), (10668541/5000000)⟩],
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

end Sharp.Step15.Projection

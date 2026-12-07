module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(489511/625000), (9348811/5000000), (9671699/5000000)⟩],
    .empty⟩

theorem checked3332 : row3332.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8001303/10000000), (18390541/10000000), (9792429/5000000)⟩],
    .empty⟩

theorem checked3333 : row3333.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64939/80000), (17907967/10000000), (19741511/10000000)⟩],
    .empty⟩

theorem checked3334 : row3334.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8257219/10000000), (8726267/5000000), (19885691/10000000)⟩],
    .empty⟩

theorem checked3335 : row3335.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8346243/10000000), (8480361/5000000), (2494713/1250000)⟩],
    .empty⟩

theorem checked3336 : row3336.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8419951/10000000), (16465443/10000000), (3997921/2000000)⟩],
    .empty⟩

theorem checked3337 : row3337.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8477473/10000000), (15967449/10000000), (3996553/2000000)⟩],
    .empty⟩

theorem checked3338 : row3338.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(106477/125000), (15467497/10000000), (3987717/2000000)⟩],
    .empty⟩

theorem checked3339 : row3339.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2126249/2500000), (14937331/10000000), (4957531/2500000)⟩],
    .empty⟩

theorem checked3340 : row3340.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8577541/10000000), (581571/400000), (19831653/10000000)⟩],
    .empty⟩

theorem checked3341 : row3341.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4322589/5000000), (2846729/2000000), (19985991/10000000)⟩,
     ⟨(4840821/10000000), (3912221/5000000), (89183/80000)⟩],
    .empty⟩

theorem checked3342 : row3342.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8699619/10000000), (6962457/5000000), (20106923/10000000)⟩,
     ⟨(4861043/10000000), (1519819/2000000), (443361/400000)⟩],
    .empty⟩

theorem checked3343 : row3343.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3344 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4367159/5000000), (13600127/10000000), (807583/400000)⟩],
    .empty⟩

theorem checked3344 : row3344.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3345 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1081597/1250000), (6632663/5000000), (4004631/2000000)⟩],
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

end Sharp.Step15.Projection

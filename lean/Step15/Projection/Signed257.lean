module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10837407/5000000), (8903761/5000000), (10175961/2500000)⟩],
    .empty⟩

theorem checked3598 : row3598.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21573191/10000000), (17688897/10000000), (8081021/2000000)⟩],
    .empty⟩

theorem checked3599 : row3599.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5366231/2500000), (17494457/10000000), (8020363/2000000)⟩],
    .empty⟩

theorem checked3600 : row3600.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21356381/10000000), (8651393/5000000), (159191/40000)⟩],
    .empty⟩

theorem checked3601 : row3601.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4248321/2000000), (17109557/10000000), (7897889/2000000)⟩],
    .empty⟩

theorem checked3602 : row3602.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21161819/10000000), (8472153/5000000), (39201071/10000000)⟩,
     ⟨(7306107/5000000), (6662577/5000000), (1576741/625000)⟩],
    .empty⟩

theorem checked3603 : row3603.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21043153/10000000), (2094249/1250000), (7777877/2000000)⟩,
     ⟨(7290037/5000000), (13173519/10000000), (5008133/2000000)⟩],
    .empty⟩

theorem checked3604 : row3604.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5230343/2500000), (4141071/2500000), (38575369/10000000)⟩,
     ⟨(14543591/10000000), (3255401/2500000), (4969833/2000000)⟩],
    .empty⟩

theorem checked3605 : row3605.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20786123/10000000), (16367797/10000000), (19126499/5000000)⟩,
     ⟨(14503741/10000000), (3217463/2500000), (12325517/5000000)⟩],
    .empty⟩

theorem checked3606 : row3606.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(826429/400000), (8090543/5000000), (18967961/5000000)⟩,
     ⟨(14463269/10000000), (12720597/10000000), (6113687/2500000)⟩],
    .empty⟩

theorem checked3607 : row3607.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5127503/2500000), (7989593/5000000), (4700451/1250000)⟩,
     ⟨(7207311/5000000), (6284079/5000000), (4849091/2000000)⟩],
    .empty⟩

theorem checked3608 : row3608.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10189481/5000000), (15793913/10000000), (18641179/5000000)⟩,
     ⟨(1795181/1250000), (12415787/10000000), (4807687/2000000)⟩],
    .empty⟩

theorem checked3609 : row3609.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5014047/2500000), (7804689/5000000), (9164707/2500000)⟩],
    .empty⟩

theorem checked3610 : row3610.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4924911/2500000), (770539/500000), (1125019/312500)⟩],
    .empty⟩

theorem checked3611 : row3611.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed257 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3598, checked3598⟩
  | ⟨1, _⟩ => ⟨row3599, checked3599⟩
  | ⟨2, _⟩ => ⟨row3600, checked3600⟩
  | ⟨3, _⟩ => ⟨row3601, checked3601⟩
  | ⟨4, _⟩ => ⟨row3602, checked3602⟩
  | ⟨5, _⟩ => ⟨row3603, checked3603⟩
  | ⟨6, _⟩ => ⟨row3604, checked3604⟩
  | ⟨7, _⟩ => ⟨row3605, checked3605⟩
  | ⟨8, _⟩ => ⟨row3606, checked3606⟩
  | ⟨9, _⟩ => ⟨row3607, checked3607⟩
  | ⟨10, _⟩ => ⟨row3608, checked3608⟩
  | ⟨11, _⟩ => ⟨row3609, checked3609⟩
  | ⟨12, _⟩ => ⟨row3610, checked3610⟩
  | ⟨13, _⟩ => ⟨row3611, checked3611⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(110049/156250), (18161861/10000000), (473039/250000)⟩],
    .empty⟩

theorem checked3332 : row3332.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(358217/500000), (17996867/10000000), (3828433/2000000)⟩],
    .empty⟩

theorem checked3333 : row3333.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3653483/5000000), (8780587/5000000), (9673509/5000000)⟩],
    .empty⟩

theorem checked3334 : row3334.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(925849/1250000), (8544607/5000000), (19479337/10000000)⟩],
    .empty⟩

theorem checked3335 : row3335.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1505521/2000000), (2080529/1250000), (1224969/625000)⟩],
    .empty⟩

theorem checked3336 : row3336.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7600567/10000000), (4040577/2500000), (3929679/2000000)⟩],
    .empty⟩

theorem checked3337 : row3337.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7658653/10000000), (3919157/2500000), (9828907/5000000)⟩],
    .empty⟩

theorem checked3338 : row3338.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(770119/1000000), (15188003/10000000), (9814573/5000000)⟩],
    .empty⟩

theorem checked3339 : row3339.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1923471/2500000), (14667999/10000000), (19535309/10000000)⟩],
    .empty⟩

theorem checked3340 : row3340.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3883077/5000000), (7140009/5000000), (19550629/10000000)⟩],
    .empty⟩

theorem checked3341 : row3341.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(391959/500000), (13994951/10000000), (19720553/10000000)⟩],
    .empty⟩

theorem checked3342 : row3342.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7928007/10000000), (274479/200000), (19879949/10000000)⟩],
    .empty⟩

theorem checked3343 : row3343.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3344 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1593539/2000000), (1340777/1000000), (9987587/5000000)⟩],
    .empty⟩

theorem checked3344 : row3344.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3345 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7867437/10000000), (3270141/2500000), (19748823/10000000)⟩],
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

end Sharp.Step16.Projection

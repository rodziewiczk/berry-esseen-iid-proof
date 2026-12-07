module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(129603/200000), (9003449/5000000), (18769211/10000000)⟩],
    .empty⟩

theorem checked3332 : row3332.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6594103/10000000), (17843323/10000000), (4748149/2500000)⟩],
    .empty⟩

theorem checked3333 : row3333.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1681563/2500000), (2175791/1250000), (1199903/625000)⟩],
    .empty⟩

theorem checked3334 : row3334.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3410043/5000000), (8467339/5000000), (19333229/10000000)⟩],
    .empty⟩

theorem checked3335 : row3335.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6931221/10000000), (4121961/2500000), (19453679/10000000)⟩],
    .empty⟩

theorem checked3336 : row3336.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3499899/5000000), (16006149/10000000), (19504723/10000000)⟩],
    .empty⟩

theorem checked3337 : row3337.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7054397/10000000), (3104133/2000000), (1951613/1000000)⟩],
    .empty⟩

theorem checked3338 : row3338.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7094389/10000000), (1503221/1000000), (4872323/2500000)⟩],
    .empty⟩

theorem checked3339 : row3339.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177249/250000), (2902893/2000000), (9699527/5000000)⟩],
    .empty⟩

theorem checked3340 : row3340.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7157661/10000000), (14132169/10000000), (9707899/5000000)⟩],
    .empty⟩

theorem checked3341 : row3341.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7228013/10000000), (13848109/10000000), (19587941/10000000)⟩],
    .empty⟩

theorem checked3342 : row3342.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1462261/2000000), (6788283/5000000), (9873979/5000000)⟩],
    .empty⟩

theorem checked3343 : row3343.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3675387/5000000), (6630943/5000000), (9922767/5000000)⟩],
    .empty⟩

theorem checked3344 : row3344.check Seed.band07.val.rho (Seed.band07.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3345 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3629159/5000000), (6467903/5000000), (4905013/2500000)⟩],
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

end Sharp.Seventeen.Projection

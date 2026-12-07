module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3415183/2500000), (2322121/1250000), (16316043/5000000)⟩],
    .empty⟩

theorem checked3206 : row3206.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1707337/1250000), (18245273/10000000), (6475641/2000000)⟩],
    .empty⟩

theorem checked3207 : row3207.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13617331/10000000), (4466909/2500000), (32086141/10000000)⟩],
    .empty⟩

theorem checked3208 : row3208.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6781653/5000000), (8744469/5000000), (31776893/10000000)⟩],
    .empty⟩

theorem checked3209 : row3209.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6750101/5000000), (17112597/10000000), (31453681/10000000)⟩],
    .empty⟩

theorem checked3210 : row3210.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13425037/10000000), (16735857/10000000), (31114743/10000000)⟩],
    .empty⟩

theorem checked3211 : row3211.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13341121/10000000), (2045267/1250000), (15381493/5000000)⟩],
    .empty⟩

theorem checked3212 : row3212.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13247211/10000000), (4000799/2500000), (7599469/2500000)⟩],
    .empty⟩

theorem checked3213 : row3213.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13115879/10000000), (15620967/10000000), (29999483/10000000)⟩],
    .empty⟩

theorem checked3214 : row3214.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1624163/1250000), (3051289/2000000), (5920469/2000000)⟩],
    .empty⟩

theorem checked3215 : row3215.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1609191/1250000), (14904173/10000000), (29202293/10000000)⟩],
    .empty⟩

theorem checked3216 : row3216.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6352139/5000000), (2903599/2000000), (898781/312500)⟩],
    .empty⟩

theorem checked3217 : row3217.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6259813/5000000), (14170279/10000000), (14120741/5000000)⟩],
    .empty⟩

theorem checked3218 : row3218.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2417957/2000000), (6895491/5000000), (6817613/2500000)⟩],
    .empty⟩

theorem checked3219 : row3219.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed229 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3206, checked3206⟩
  | ⟨1, _⟩ => ⟨row3207, checked3207⟩
  | ⟨2, _⟩ => ⟨row3208, checked3208⟩
  | ⟨3, _⟩ => ⟨row3209, checked3209⟩
  | ⟨4, _⟩ => ⟨row3210, checked3210⟩
  | ⟨5, _⟩ => ⟨row3211, checked3211⟩
  | ⟨6, _⟩ => ⟨row3212, checked3212⟩
  | ⟨7, _⟩ => ⟨row3213, checked3213⟩
  | ⟨8, _⟩ => ⟨row3214, checked3214⟩
  | ⟨9, _⟩ => ⟨row3215, checked3215⟩
  | ⟨10, _⟩ => ⟨row3216, checked3216⟩
  | ⟨11, _⟩ => ⟨row3217, checked3217⟩
  | ⟨12, _⟩ => ⟨row3218, checked3218⟩
  | ⟨13, _⟩ => ⟨row3219, checked3219⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

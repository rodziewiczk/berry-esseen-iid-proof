module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5684139/10000000), (1060197/625000), (4505411/2500000)⟩],
    .empty⟩

theorem checked2422 : row2422.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(229849/400000), (667149/400000), (4535349/2500000)⟩],
    .empty⟩

theorem checked2423 : row2423.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1160391/2000000), (508917/312500), (18232931/10000000)⟩],
    .empty⟩

theorem checked2424 : row2424.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2925369/5000000), (198619/125000), (571777/312500)⟩],
    .empty⟩

theorem checked2425 : row2425.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235683/400000), (15491661/10000000), (572933/312500)⟩],
    .empty⟩

theorem checked2426 : row2426.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2962777/5000000), (7546089/5000000), (9172301/5000000)⟩],
    .empty⟩

theorem checked2427 : row2427.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(46491/78125), (14691483/10000000), (572807/312500)⟩],
    .empty⟩

theorem checked2428 : row2428.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1193541/2000000), (14289993/10000000), (9145129/5000000)⟩],
    .empty⟩

theorem checked2429 : row2429.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2968409/5000000), (3460653/2500000), (4546577/2500000)⟩],
    .empty⟩

theorem checked2430 : row2430.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(593633/1000000), (2688841/2000000), (18099687/10000000)⟩],
    .empty⟩

theorem checked2431 : row2431.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1477283/2500000), (3260837/2500000), (3594483/2000000)⟩],
    .empty⟩

theorem checked2432 : row2432.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5955411/10000000), (6392957/5000000), (18012421/10000000)⟩],
    .empty⟩

theorem checked2433 : row2433.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(186901/312500), (12538601/10000000), (9042981/5000000)⟩],
    .empty⟩

theorem checked2434 : row2434.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956389/5000000), (12266617/10000000), (358387/200000)⟩],
    .empty⟩

theorem checked2435 : row2435.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed173 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2422, checked2422⟩
  | ⟨1, _⟩ => ⟨row2423, checked2423⟩
  | ⟨2, _⟩ => ⟨row2424, checked2424⟩
  | ⟨3, _⟩ => ⟨row2425, checked2425⟩
  | ⟨4, _⟩ => ⟨row2426, checked2426⟩
  | ⟨5, _⟩ => ⟨row2427, checked2427⟩
  | ⟨6, _⟩ => ⟨row2428, checked2428⟩
  | ⟨7, _⟩ => ⟨row2429, checked2429⟩
  | ⟨8, _⟩ => ⟨row2430, checked2430⟩
  | ⟨9, _⟩ => ⟨row2431, checked2431⟩
  | ⟨10, _⟩ => ⟨row2432, checked2432⟩
  | ⟨11, _⟩ => ⟨row2433, checked2433⟩
  | ⟨12, _⟩ => ⟨row2434, checked2434⟩
  | ⟨13, _⟩ => ⟨row2435, checked2435⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

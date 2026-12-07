module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6747061/10000000), (3454153/2000000), (3664403/2000000)⟩],
    .empty⟩

theorem checked2422 : row2422.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(426099/625000), (8492579/5000000), (18437767/10000000)⟩],
    .empty⟩

theorem checked2423 : row2423.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6880897/10000000), (1659137/1000000), (4631379/2500000)⟩],
    .empty⟩

theorem checked2424 : row2424.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6936323/10000000), (16195189/10000000), (18585879/10000000)⟩],
    .empty⟩

theorem checked2425 : row2425.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6983289/10000000), (1974627/1250000), (18619513/10000000)⟩],
    .empty⟩

theorem checked2426 : row2426.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7021323/10000000), (1924657/1250000), (18627111/10000000)⟩],
    .empty⟩

theorem checked2427 : row2427.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(110157/156250), (14996311/10000000), (1163087/625000)⟩],
    .empty⟩

theorem checked2428 : row2428.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3534587/5000000), (3648647/2500000), (18567089/10000000)⟩],
    .empty⟩

theorem checked2429 : row2429.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3514187/5000000), (14142463/10000000), (18456341/10000000)⟩],
    .empty⟩

theorem checked2430 : row2430.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7027753/10000000), (6870161/5000000), (4591851/2500000)⟩],
    .empty⟩

theorem checked2431 : row2431.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(699277/1000000), (104124/78125), (18234839/10000000)⟩],
    .empty⟩

theorem checked2432 : row2432.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3522917/5000000), (1633813/1250000), (18273373/10000000)⟩,
     ⟨(4150313/10000000), (3642027/5000000), (10324747/10000000)⟩],
    .empty⟩

theorem checked2433 : row2433.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2434 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(70711/100000), (12820641/10000000), (1834303/1000000)⟩],
    .empty⟩

theorem checked2434 : row2434.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2435 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1747099/2500000), (313621/250000), (4543233/2500000)⟩],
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

end Sharp.Step15.Projection

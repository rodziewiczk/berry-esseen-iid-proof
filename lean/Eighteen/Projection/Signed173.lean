module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(260669/500000), (33359/20000), (4445551/2500000)⟩],
    .empty⟩

theorem checked2422 : row2422.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2654177/5000000), (16454393/10000000), (179533/100000)⟩],
    .empty⟩

theorem checked2423 : row2423.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1340601/2500000), (401831/250000), (180537/100000)⟩],
    .empty⟩

theorem checked2424 : row2424.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1081997/2000000), (3922211/2500000), (1132883/625000)⟩],
    .empty⟩

theorem checked2425 : row2425.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2725303/5000000), (15301647/10000000), (18171231/10000000)⟩],
    .empty⟩

theorem checked2426 : row2426.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5483857/10000000), (1491209/1000000), (18189699/10000000)⟩],
    .empty⟩

theorem checked2427 : row2427.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5509411/10000000), (1815077/1250000), (18182247/10000000)⟩],
    .empty⟩

theorem checked2428 : row2428.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5491973/10000000), (1408409/1000000), (4527671/2500000)⟩],
    .empty⟩

theorem checked2429 : row2429.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8596/15625), (6845011/5000000), (9026957/5000000)⟩],
    .empty⟩

theorem checked2430 : row2430.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5502653/10000000), (2660909/2000000), (17973429/10000000)⟩],
    .empty⟩

theorem checked2431 : row2431.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5479913/10000000), (12911497/10000000), (17853147/10000000)⟩],
    .empty⟩

theorem checked2432 : row2432.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5524949/10000000), (12659741/10000000), (71593/40000)⟩],
    .empty⟩

theorem checked2433 : row2433.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5551559/10000000), (12418637/10000000), (8988767/5000000)⟩],
    .empty⟩

theorem checked2434 : row2434.check Seed.band05.val.rho (Seed.band05.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2744371/5000000), (12153057/10000000), (17810717/10000000)⟩],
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

end Sharp.Eighteen.Projection

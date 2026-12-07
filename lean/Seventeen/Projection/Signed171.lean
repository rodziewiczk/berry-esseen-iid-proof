module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1366329/2000000), (17199761/10000000), (20557659/10000000)⟩],
    .empty⟩

theorem checked2394 : row2394.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6887181/10000000), (1689463/1000000), (20605929/10000000)⟩],
    .empty⟩

theorem checked2395 : row2395.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6934853/10000000), (8256129/5000000), (10313797/5000000)⟩],
    .empty⟩

theorem checked2396 : row2396.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6951007/10000000), (8051071/5000000), (20599973/10000000)⟩],
    .empty⟩

theorem checked2397 : row2397.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(279277/400000), (3929209/2500000), (20570959/10000000)⟩],
    .empty⟩

theorem checked2398 : row2398.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3502049/5000000), (15330613/10000000), (20517647/10000000)⟩],
    .empty⟩

theorem checked2399 : row2399.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6978239/10000000), (14899923/10000000), (20402361/10000000)⟩],
    .empty⟩

theorem checked2400 : row2400.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(436407/625000), (7256493/5000000), (10151541/5000000)⟩],
    .empty⟩

theorem checked2401 : row2401.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(695489/1000000), (1762563/1250000), (20159597/10000000)⟩],
    .empty⟩

theorem checked2402 : row2402.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3470557/5000000), (13725097/10000000), (5004311/2500000)⟩],
    .empty⟩

theorem checked2403 : row2403.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(344787/500000), (13329683/10000000), (4958149/2500000)⟩],
    .empty⟩

theorem checked2404 : row2404.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1706741/2500000), (12919237/10000000), (980717/500000)⟩],
    .empty⟩

theorem checked2405 : row2405.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6764507/10000000), (12526337/10000000), (9695823/5000000)⟩],
    .empty⟩

theorem checked2406 : row2406.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6591383/10000000), (6064133/5000000), (9445161/5000000)⟩],
    .empty⟩

theorem checked2407 : row2407.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed171 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2394, checked2394⟩
  | ⟨1, _⟩ => ⟨row2395, checked2395⟩
  | ⟨2, _⟩ => ⟨row2396, checked2396⟩
  | ⟨3, _⟩ => ⟨row2397, checked2397⟩
  | ⟨4, _⟩ => ⟨row2398, checked2398⟩
  | ⟨5, _⟩ => ⟨row2399, checked2399⟩
  | ⟨6, _⟩ => ⟨row2400, checked2400⟩
  | ⟨7, _⟩ => ⟨row2401, checked2401⟩
  | ⟨8, _⟩ => ⟨row2402, checked2402⟩
  | ⟨9, _⟩ => ⟨row2403, checked2403⟩
  | ⟨10, _⟩ => ⟨row2404, checked2404⟩
  | ⟨11, _⟩ => ⟨row2405, checked2405⟩
  | ⟨12, _⟩ => ⟨row2406, checked2406⟩
  | ⟨13, _⟩ => ⟨row2407, checked2407⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

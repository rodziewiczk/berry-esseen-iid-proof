module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5932683/10000000), (1102749/625000), (1330397/1000000)⟩],
    .empty⟩

theorem checked2506 : row2506.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5945141/10000000), (1096889/625000), (6774627/5000000)⟩],
    .empty⟩

theorem checked2507 : row2507.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5919721/10000000), (17278509/10000000), (2762401/2000000)⟩],
    .empty⟩

theorem checked2508 : row2508.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1480551/2500000), (17165709/10000000), (14195297/10000000)⟩],
    .empty⟩

theorem checked2509 : row2509.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1184607/2000000), (3412707/2000000), (7290337/5000000)⟩],
    .empty⟩

theorem checked2510 : row2510.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5897059/10000000), (16925109/10000000), (14924553/10000000)⟩],
    .empty⟩

theorem checked2511 : row2511.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2953267/5000000), (262721/156250), (7646583/5000000)⟩,
     ⟨(1866871/5000000), (370461/400000), (4707447/5000000)⟩],
    .empty⟩

theorem checked2512 : row2512.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2936747/5000000), (4162693/2500000), (3120357/2000000)⟩,
     ⟨(3801021/10000000), (568413/625000), (9602771/10000000)⟩],
    .empty⟩

theorem checked2513 : row2513.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5860667/10000000), (16499261/10000000), (7958153/5000000)⟩,
     ⟨(3864313/10000000), (8926361/10000000), (1952143/2000000)⟩],
    .empty⟩

theorem checked2514 : row2514.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(363863/625000), (2039009/1250000), (2023407/1250000)⟩,
     ⟨(783801/2000000), (2188047/2500000), (2468091/2500000)⟩],
    .empty⟩

theorem checked2515 : row2515.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5853341/10000000), (805671/500000), (8219343/5000000)⟩,
     ⟨(3947133/10000000), (8588579/10000000), (4935791/5000000)⟩],
    .empty⟩

theorem checked2516 : row2516.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5936281/10000000), (7951831/5000000), (4167537/2500000)⟩,
     ⟨(3974521/10000000), (4214601/5000000), (9871589/10000000)⟩],
    .empty⟩

theorem checked2517 : row2517.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2518 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3007071/5000000), (15683177/10000000), (3376251/2000000)⟩,
     ⟨(3998371/10000000), (165337/200000), (4928981/5000000)⟩],
    .empty⟩

theorem checked2518 : row2518.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2519 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1212643/2000000), (7726187/5000000), (679843/400000)⟩,
     ⟨(796011/2000000), (2024563/2500000), (4830369/5000000)⟩],
    .empty⟩

theorem checked2519 : row2519.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed179 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2506, checked2506⟩
  | ⟨1, _⟩ => ⟨row2507, checked2507⟩
  | ⟨2, _⟩ => ⟨row2508, checked2508⟩
  | ⟨3, _⟩ => ⟨row2509, checked2509⟩
  | ⟨4, _⟩ => ⟨row2510, checked2510⟩
  | ⟨5, _⟩ => ⟨row2511, checked2511⟩
  | ⟨6, _⟩ => ⟨row2512, checked2512⟩
  | ⟨7, _⟩ => ⟨row2513, checked2513⟩
  | ⟨8, _⟩ => ⟨row2514, checked2514⟩
  | ⟨9, _⟩ => ⟨row2515, checked2515⟩
  | ⟨10, _⟩ => ⟨row2516, checked2516⟩
  | ⟨11, _⟩ => ⟨row2517, checked2517⟩
  | ⟨12, _⟩ => ⟨row2518, checked2518⟩
  | ⟨13, _⟩ => ⟨row2519, checked2519⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

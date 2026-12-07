module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2948839/5000000), (107113/80000), (4072541/2000000)⟩],
    .empty⟩

theorem checked476 : row476.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2949407/5000000), (13374177/10000000), (20345421/10000000)⟩],
    .empty⟩

theorem checked477 : row477.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1474917/2500000), (13358417/10000000), (4065439/2000000)⟩],
    .empty⟩

theorem checked478 : row478.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(73753/125000), (1661251/1250000), (20308033/10000000)⟩],
    .empty⟩

theorem checked479 : row479.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5900529/10000000), (13218613/10000000), (20287943/10000000)⟩],
    .empty⟩

theorem checked480 : row480.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1180107/2000000), (13147303/10000000), (2026693/1000000)⟩],
    .empty⟩

theorem checked481 : row481.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5877017/10000000), (3261017/2500000), (20217157/10000000)⟩],
    .empty⟩

theorem checked482 : row482.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(734557/1250000), (12973379/10000000), (10097177/5000000)⟩],
    .empty⟩

theorem checked483 : row483.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(587561/1000000), (12905427/10000000), (20170647/10000000)⟩],
    .empty⟩

theorem checked484 : row484.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5874481/10000000), (12837547/10000000), (10073021/5000000)⟩],
    .empty⟩

theorem checked485 : row485.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1468267/2500000), (12769739/10000000), (4024109/2000000)⟩],
    .empty⟩

theorem checked486 : row486.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2933263/5000000), (1587751/1250000), (5019151/2500000)⟩],
    .empty⟩

theorem checked487 : row487.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2920999/5000000), (6317177/5000000), (19967527/10000000)⟩],
    .empty⟩

theorem checked488 : row488.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5799131/10000000), (1254291/1000000), (4959/2500)⟩],
    .empty⟩

theorem checked489 : row489.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed034 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row476, checked476⟩
  | ⟨1, _⟩ => ⟨row477, checked477⟩
  | ⟨2, _⟩ => ⟨row478, checked478⟩
  | ⟨3, _⟩ => ⟨row479, checked479⟩
  | ⟨4, _⟩ => ⟨row480, checked480⟩
  | ⟨5, _⟩ => ⟨row481, checked481⟩
  | ⟨6, _⟩ => ⟨row482, checked482⟩
  | ⟨7, _⟩ => ⟨row483, checked483⟩
  | ⟨8, _⟩ => ⟨row484, checked484⟩
  | ⟨9, _⟩ => ⟨row485, checked485⟩
  | ⟨10, _⟩ => ⟨row486, checked486⟩
  | ⟨11, _⟩ => ⟨row487, checked487⟩
  | ⟨12, _⟩ => ⟨row488, checked488⟩
  | ⟨13, _⟩ => ⟨row489, checked489⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

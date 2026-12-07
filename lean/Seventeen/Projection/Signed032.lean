module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6474777/10000000), (1318731/1000000), (2176393/1000000)⟩],
    .empty⟩

theorem checked448 : row448.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3237311/5000000), (6590017/5000000), (21749867/10000000)⟩],
    .empty⟩

theorem checked449 : row449.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(809297/1250000), (13172493/10000000), (21735527/10000000)⟩],
    .empty⟩

theorem checked450 : row450.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6474039/10000000), (13164691/10000000), (21720911/10000000)⟩],
    .empty⟩

theorem checked451 : row451.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1618403/2500000), (13156633/10000000), (1085301/500000)⟩],
    .empty⟩

theorem checked452 : row452.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3236547/5000000), (82177/62500), (4338171/2000000)⟩],
    .empty⟩

theorem checked453 : row453.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1618121/2500000), (6561007/5000000), (10837709/5000000)⟩],
    .empty⟩

theorem checked454 : row454.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1294357/2000000), (6542677/5000000), (5414927/2500000)⟩],
    .empty⟩

theorem checked455 : row455.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6459769/10000000), (13048719/10000000), (2700543/1250000)⟩],
    .empty⟩

theorem checked456 : row456.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(803531/1250000), (6494369/5000000), (430463/200000)⟩],
    .empty⟩

theorem checked457 : row457.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6414779/10000000), (12952163/10000000), (10731353/5000000)⟩],
    .empty⟩

theorem checked458 : row458.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256049/400000), (12915613/10000000), (2675247/1250000)⟩],
    .empty⟩

theorem checked459 : row459.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(638759/1000000), (12879089/10000000), (21340963/10000000)⟩],
    .empty⟩

theorem checked460 : row460.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(50991/80000), (401331/312500), (21279673/10000000)⟩],
    .empty⟩

theorem checked461 : row461.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed032 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row448, checked448⟩
  | ⟨1, _⟩ => ⟨row449, checked449⟩
  | ⟨2, _⟩ => ⟨row450, checked450⟩
  | ⟨3, _⟩ => ⟨row451, checked451⟩
  | ⟨4, _⟩ => ⟨row452, checked452⟩
  | ⟨5, _⟩ => ⟨row453, checked453⟩
  | ⟨6, _⟩ => ⟨row454, checked454⟩
  | ⟨7, _⟩ => ⟨row455, checked455⟩
  | ⟨8, _⟩ => ⟨row456, checked456⟩
  | ⟨9, _⟩ => ⟨row457, checked457⟩
  | ⟨10, _⟩ => ⟨row458, checked458⟩
  | ⟨11, _⟩ => ⟨row459, checked459⟩
  | ⟨12, _⟩ => ⟨row460, checked460⟩
  | ⟨13, _⟩ => ⟨row461, checked461⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3026863/5000000), (6555509/5000000), (5423051/2500000)⟩],
    .empty⟩

theorem checked448 : row448.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3026787/5000000), (13103801/10000000), (169361/78125)⟩],
    .empty⟩

theorem checked449 : row449.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(756667/1250000), (13096319/10000000), (4332787/2000000)⟩],
    .empty⟩

theorem checked450 : row450.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1513253/2500000), (204509/156250), (4329877/2000000)⟩],
    .empty⟩

theorem checked451 : row451.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3026301/5000000), (13080577/10000000), (33804/15625)⟩],
    .empty⟩

theorem checked452 : row452.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6052107/10000000), (3268081/2500000), (1080973/500000)⟩],
    .empty⟩

theorem checked453 : row453.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3025763/5000000), (6523039/5000000), (2700511/1250000)⟩],
    .empty⟩

theorem checked454 : row454.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302543/500000), (6504739/5000000), (21588443/10000000)⟩],
    .empty⟩

theorem checked455 : row455.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(241581/400000), (1621613/1250000), (2153309/1000000)⟩],
    .empty⟩

theorem checked456 : row456.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6010751/10000000), (3228549/2500000), (4290603/2000000)⟩],
    .empty⟩

theorem checked457 : row457.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2999023/5000000), (12877681/10000000), (334259/156250)⟩],
    .empty⟩

theorem checked458 : row458.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5985261/10000000), (1605149/1250000), (21331849/10000000)⟩],
    .empty⟩

theorem checked459 : row459.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14931/25000), (12804729/10000000), (531771/250000)⟩],
    .empty⟩

theorem checked460 : row460.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5959463/10000000), (12768293/10000000), (10604777/5000000)⟩],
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

end Sharp.Eighteen.Projection

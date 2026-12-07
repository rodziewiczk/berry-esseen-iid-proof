module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217613/312500), (13281751/10000000), (4370261/2000000)⟩],
    .empty⟩

theorem checked448 : row448.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6963459/10000000), (13274071/10000000), (10918581/5000000)⟩],
    .empty⟩

theorem checked449 : row449.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3481603/5000000), (3316529/2500000), (10911371/5000000)⟩],
    .empty⟩

theorem checked450 : row450.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(870357/1250000), (414309/312500), (21808047/10000000)⟩],
    .empty⟩

theorem checked451 : row451.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6962409/10000000), (13249473/10000000), (21793077/10000000)⟩],
    .empty⟩

theorem checked452 : row452.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1392373/2000000), (13241091/10000000), (10888917/5000000)⟩],
    .empty⟩

theorem checked453 : row453.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(278449/400000), (6607357/5000000), (21762319/10000000)⟩],
    .empty⟩

theorem checked454 : row454.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(870061/1250000), (6588991/5000000), (21746533/10000000)⟩],
    .empty⟩

theorem checked455 : row455.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3473853/5000000), (525651/400000), (21691157/10000000)⟩],
    .empty⟩

theorem checked456 : row456.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(345643/500000), (13079779/10000000), (5402157/2500000)⟩],
    .empty⟩

theorem checked457 : row457.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(689853/1000000), (3260783/2500000), (1077409/500000)⟩],
    .empty⟩

theorem checked458 : row458.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6884109/10000000), (13006511/10000000), (10743723/5000000)⟩],
    .empty⟩

theorem checked459 : row459.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6869601/10000000), (2593983/2000000), (21426431/10000000)⟩],
    .empty⟩

theorem checked460 : row460.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6855007/10000000), (6466673/5000000), (21365139/10000000)⟩],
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

end Sharp.Step16.Projection

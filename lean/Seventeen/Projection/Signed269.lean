module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(253369/312500), (3837411/2000000), (5387649/2500000)⟩],
    .empty⟩

theorem checked3766 : row3766.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4123611/5000000), (4695081/2500000), (10865887/5000000)⟩],
    .empty⟩

theorem checked3767 : row3767.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8400801/10000000), (9150263/5000000), (2735719/1250000)⟩],
    .empty⟩

theorem checked3768 : row3768.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127047/2500000), (4446389/2500000), (10981131/5000000)⟩],
    .empty⟩

theorem checked3769 : row3769.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1719491/2000000), (2158081/1250000), (5497403/2500000)⟩],
    .empty⟩

theorem checked3770 : row3770.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4333807/5000000), (3347767/2000000), (5492451/2500000)⟩],
    .empty⟩

theorem checked3771 : row3771.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4344293/5000000), (4045293/2500000), (21880477/10000000)⟩],
    .empty⟩

theorem checked3772 : row3772.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2179661/2500000), (7824309/5000000), (21772643/10000000)⟩],
    .empty⟩

theorem checked3773 : row3773.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2182049/2500000), (1889277/1250000), (21623597/10000000)⟩],
    .empty⟩

theorem checked3774 : row3774.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1737629/2000000), (3642793/2500000), (21411841/10000000)⟩],
    .empty⟩

theorem checked3775 : row3775.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8688661/10000000), (1765131/1250000), (21279063/10000000)⟩],
    .empty⟩

theorem checked3776 : row3776.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2182879/2500000), (6899637/5000000), (5342693/2500000)⟩],
    .empty⟩

theorem checked3777 : row3777.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8752927/10000000), (13460307/10000000), (10709253/5000000)⟩],
    .empty⟩

theorem checked3778 : row3778.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3779 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4299061/5000000), (13082729/10000000), (21117143/10000000)⟩],
    .empty⟩

theorem checked3779 : row3779.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed269 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3766, checked3766⟩
  | ⟨1, _⟩ => ⟨row3767, checked3767⟩
  | ⟨2, _⟩ => ⟨row3768, checked3768⟩
  | ⟨3, _⟩ => ⟨row3769, checked3769⟩
  | ⟨4, _⟩ => ⟨row3770, checked3770⟩
  | ⟨5, _⟩ => ⟨row3771, checked3771⟩
  | ⟨6, _⟩ => ⟨row3772, checked3772⟩
  | ⟨7, _⟩ => ⟨row3773, checked3773⟩
  | ⟨8, _⟩ => ⟨row3774, checked3774⟩
  | ⟨9, _⟩ => ⟨row3775, checked3775⟩
  | ⟨10, _⟩ => ⟨row3776, checked3776⟩
  | ⟨11, _⟩ => ⟨row3777, checked3777⟩
  | ⟨12, _⟩ => ⟨row3778, checked3778⟩
  | ⟨13, _⟩ => ⟨row3779, checked3779⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

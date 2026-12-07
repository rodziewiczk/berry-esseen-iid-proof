module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20098487/10000000), (17648787/10000000), (40574173/10000000)⟩],
    .empty⟩

theorem checked3598 : row3598.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(500131/250000), (8767959/5000000), (40277169/10000000)⟩],
    .empty⟩

theorem checked3599 : row3599.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19906403/10000000), (8672179/5000000), (7995197/2000000)⟩],
    .empty⟩

theorem checked3600 : row3600.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19806649/10000000), (8577527/5000000), (39673597/10000000)⟩],
    .empty⟩

theorem checked3601 : row3601.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19701651/10000000), (135717/80000), (39367317/10000000)⟩],
    .empty⟩

theorem checked3602 : row3602.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4906609/2500000), (16800031/10000000), (39079159/10000000)⟩],
    .empty⟩

theorem checked3603 : row3603.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1951719/1000000), (3322407/2000000), (19384543/5000000)⟩],
    .empty⟩

theorem checked3604 : row3604.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2425627/1250000), (16424621/10000000), (19228329/5000000)⟩],
    .empty⟩

theorem checked3605 : row3605.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(964357/500000), (8117823/5000000), (38140163/10000000)⟩],
    .empty⟩

theorem checked3606 : row3606.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(479257/250000), (16050209/10000000), (37823829/10000000)⟩],
    .empty⟩

theorem checked3607 : row3607.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19032819/10000000), (15851843/10000000), (37494141/10000000)⟩],
    .empty⟩

theorem checked3608 : row3608.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18911869/10000000), (15668733/10000000), (7434871/2000000)⟩],
    .empty⟩

theorem checked3609 : row3609.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18611391/10000000), (15486339/10000000), (36551799/10000000)⟩],
    .empty⟩

theorem checked3610 : row3610.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9140009/5000000), (3822581/2500000), (35894921/10000000)⟩],
    .empty⟩

theorem checked3611 : row3611.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed257 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3598, checked3598⟩
  | ⟨1, _⟩ => ⟨row3599, checked3599⟩
  | ⟨2, _⟩ => ⟨row3600, checked3600⟩
  | ⟨3, _⟩ => ⟨row3601, checked3601⟩
  | ⟨4, _⟩ => ⟨row3602, checked3602⟩
  | ⟨5, _⟩ => ⟨row3603, checked3603⟩
  | ⟨6, _⟩ => ⟨row3604, checked3604⟩
  | ⟨7, _⟩ => ⟨row3605, checked3605⟩
  | ⟨8, _⟩ => ⟨row3606, checked3606⟩
  | ⟨9, _⟩ => ⟨row3607, checked3607⟩
  | ⟨10, _⟩ => ⟨row3608, checked3608⟩
  | ⟨11, _⟩ => ⟨row3609, checked3609⟩
  | ⟨12, _⟩ => ⟨row3610, checked3610⟩
  | ⟨13, _⟩ => ⟨row3611, checked3611⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

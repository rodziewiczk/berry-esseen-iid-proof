module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8758591/5000000), (4338981/2500000), (40319929/10000000)⟩],
    .empty⟩

theorem checked3598 : row3598.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8731721/5000000), (17271461/10000000), (2502907/625000)⟩],
    .empty⟩

theorem checked3599 : row3599.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4345179/2500000), (3417403/2000000), (4968949/1250000)⟩],
    .empty⟩

theorem checked3600 : row3600.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17296319/10000000), (2113/1250), (39454771/10000000)⟩],
    .empty⟩

theorem checked3601 : row3601.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17207961/10000000), (16720367/10000000), (19577223/5000000)⟩],
    .empty⟩

theorem checked3602 : row3602.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17117933/10000000), (129204/78125), (9713071/2500000)⟩],
    .empty⟩

theorem checked3603 : row3603.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17048959/10000000), (16377053/10000000), (38564471/10000000)⟩],
    .empty⟩

theorem checked3604 : row3604.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4238341/2500000), (4048863/2500000), (38257123/10000000)⟩],
    .empty⟩

theorem checked3605 : row3605.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16854187/10000000), (16013473/10000000), (37946661/10000000)⟩],
    .empty⟩

theorem checked3606 : row3606.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8376749/5000000), (1583289/1000000), (1881729/500000)⟩],
    .empty⟩

theorem checked3607 : row3607.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16646419/10000000), (7824727/5000000), (37317441/10000000)⟩],
    .empty⟩

theorem checked3608 : row3608.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1033919/625000), (15471559/10000000), (4625273/1250000)⟩],
    .empty⟩

theorem checked3609 : row3609.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16275761/10000000), (3823453/2500000), (36376363/10000000)⟩],
    .empty⟩

theorem checked3610 : row3610.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1598863/1000000), (7552031/5000000), (7145479/2000000)⟩],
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

end Sharp.Eighteen.Projection

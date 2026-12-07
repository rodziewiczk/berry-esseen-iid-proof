module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14262003/10000000), (10656649/5000000), (3123511/1000000)⟩],
    .empty⟩

theorem checked4606 : row4606.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14348669/10000000), (2589447/1250000), (3106091/1000000)⟩],
    .empty⟩

theorem checked4607 : row4607.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14441833/10000000), (20142989/10000000), (3857661/1250000)⟩],
    .empty⟩

theorem checked4608 : row4608.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2894119/2000000), (19538143/10000000), (15295187/5000000)⟩],
    .empty⟩

theorem checked4609 : row4609.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7234169/5000000), (3785993/2000000), (15137139/5000000)⟩],
    .empty⟩

theorem checked4610 : row4610.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14431539/10000000), (18316519/10000000), (29913197/10000000)⟩],
    .empty⟩

theorem checked4611 : row4611.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(574733/400000), (708207/400000), (29514787/10000000)⟩],
    .empty⟩

theorem checked4612 : row4612.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7120173/5000000), (136523/80000), (1452793/500000)⟩],
    .empty⟩

theorem checked4613 : row4613.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14119317/10000000), (8237179/5000000), (28585211/10000000)⟩],
    .empty⟩

theorem checked4614 : row4614.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6968307/5000000), (7929911/5000000), (438429/156250)⟩],
    .empty⟩

theorem checked4615 : row4615.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13728727/10000000), (15248821/10000000), (13751839/5000000)⟩],
    .empty⟩

theorem checked4616 : row4616.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(674851/500000), (7321221/5000000), (1682487/625000)⟩],
    .empty⟩

theorem checked4617 : row4617.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13242991/10000000), (14041777/10000000), (13154819/5000000)⟩],
    .empty⟩

theorem checked4618 : row4618.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12598451/10000000), (13425521/10000000), (12523213/5000000)⟩],
    .empty⟩

theorem checked4619 : row4619.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed329 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4606, checked4606⟩
  | ⟨1, _⟩ => ⟨row4607, checked4607⟩
  | ⟨2, _⟩ => ⟨row4608, checked4608⟩
  | ⟨3, _⟩ => ⟨row4609, checked4609⟩
  | ⟨4, _⟩ => ⟨row4610, checked4610⟩
  | ⟨5, _⟩ => ⟨row4611, checked4611⟩
  | ⟨6, _⟩ => ⟨row4612, checked4612⟩
  | ⟨7, _⟩ => ⟨row4613, checked4613⟩
  | ⟨8, _⟩ => ⟨row4614, checked4614⟩
  | ⟨9, _⟩ => ⟨row4615, checked4615⟩
  | ⟨10, _⟩ => ⟨row4616, checked4616⟩
  | ⟨11, _⟩ => ⟨row4617, checked4617⟩
  | ⟨12, _⟩ => ⟨row4618, checked4618⟩
  | ⟨13, _⟩ => ⟨row4619, checked4619⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

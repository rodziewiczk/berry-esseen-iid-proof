module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18373983/10000000), (1876117/1000000), (7568927/2000000)⟩],
    .empty⟩

theorem checked3626 : row3626.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(571593/312500), (2308923/1250000), (1873791/500000)⟩],
    .empty⟩

theorem checked3627 : row3627.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18195921/10000000), (9074451/5000000), (370959/100000)⟩],
    .empty⟩

theorem checked3628 : row3628.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18059713/10000000), (17800883/10000000), (36686439/10000000)⟩],
    .empty⟩

theorem checked3629 : row3629.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8974933/5000000), (1748257/1000000), (18145529/5000000)⟩],
    .empty⟩

theorem checked3630 : row3630.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17831457/10000000), (17170751/10000000), (17943731/5000000)⟩],
    .empty⟩

theorem checked3631 : row3631.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17702443/10000000), (16864037/10000000), (1108579/312500)⟩],
    .empty⟩

theorem checked3632 : row3632.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3513539/2000000), (8280031/5000000), (8763883/2500000)⟩],
    .empty⟩

theorem checked3633 : row3633.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17392331/10000000), (507243/312500), (17304213/5000000)⟩],
    .empty⟩

theorem checked3634 : row3634.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17242619/10000000), (7965207/5000000), (34175523/10000000)⟩],
    .empty⟩

theorem checked3635 : row3635.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4270721/2500000), (15628229/10000000), (16867111/5000000)⟩],
    .empty⟩

theorem checked3636 : row3636.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16873381/10000000), (3058951/2000000), (8314843/2500000)⟩],
    .empty⟩

theorem checked3637 : row3637.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1035307/625000), (14999897/10000000), (32564847/10000000)⟩],
    .empty⟩

theorem checked3638 : row3638.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2008037/1250000), (7335977/5000000), (31582011/10000000)⟩],
    .empty⟩

theorem checked3639 : row3639.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed259 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3626, checked3626⟩
  | ⟨1, _⟩ => ⟨row3627, checked3627⟩
  | ⟨2, _⟩ => ⟨row3628, checked3628⟩
  | ⟨3, _⟩ => ⟨row3629, checked3629⟩
  | ⟨4, _⟩ => ⟨row3630, checked3630⟩
  | ⟨5, _⟩ => ⟨row3631, checked3631⟩
  | ⟨6, _⟩ => ⟨row3632, checked3632⟩
  | ⟨7, _⟩ => ⟨row3633, checked3633⟩
  | ⟨8, _⟩ => ⟨row3634, checked3634⟩
  | ⟨9, _⟩ => ⟨row3635, checked3635⟩
  | ⟨10, _⟩ => ⟨row3636, checked3636⟩
  | ⟨11, _⟩ => ⟨row3637, checked3637⟩
  | ⟨12, _⟩ => ⟨row3638, checked3638⟩
  | ⟨13, _⟩ => ⟨row3639, checked3639⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

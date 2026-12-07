module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2565061/2000000), (9380701/5000000), (972097/312500)⟩],
    .empty⟩

theorem checked3220 : row3220.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(800857/625000), (9183347/5000000), (15433247/5000000)⟩],
    .empty⟩

theorem checked3221 : row3221.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12789159/10000000), (17957629/10000000), (15302317/5000000)⟩],
    .empty⟩

theorem checked3222 : row3222.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6389753/5000000), (4393689/2500000), (30343717/10000000)⟩],
    .empty⟩

theorem checked3223 : row3223.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2545517/2000000), (3432837/2000000), (7510133/2500000)⟩],
    .empty⟩

theorem checked3224 : row3224.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3166239/2500000), (1675591/1000000), (29720093/10000000)⟩],
    .empty⟩

theorem checked3225 : row3225.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6294339/5000000), (3269449/2000000), (1836299/625000)⟩],
    .empty⟩

theorem checked3226 : row3226.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3118827/2500000), (15925353/10000000), (29005519/10000000)⟩],
    .empty⟩

theorem checked3227 : row3227.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12376123/10000000), (1941831/1250000), (28633499/10000000)⟩],
    .empty⟩

theorem checked3228 : row3228.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12267233/10000000), (236667/156250), (3530889/1250000)⟩],
    .empty⟩

theorem checked3229 : row3229.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(378559/312500), (14730449/10000000), (27820733/10000000)⟩],
    .empty⟩

theorem checked3230 : row3230.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11986281/10000000), (3587127/2500000), (27407359/10000000)⟩],
    .empty⟩

theorem checked3231 : row3231.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5891773/5000000), (6966491/5000000), (3362389/1250000)⟩],
    .empty⟩

theorem checked3232 : row3232.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11369819/10000000), (13542353/10000000), (1619949/625000)⟩],
    .empty⟩

theorem checked3233 : row3233.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed230 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3220, checked3220⟩
  | ⟨1, _⟩ => ⟨row3221, checked3221⟩
  | ⟨2, _⟩ => ⟨row3222, checked3222⟩
  | ⟨3, _⟩ => ⟨row3223, checked3223⟩
  | ⟨4, _⟩ => ⟨row3224, checked3224⟩
  | ⟨5, _⟩ => ⟨row3225, checked3225⟩
  | ⟨6, _⟩ => ⟨row3226, checked3226⟩
  | ⟨7, _⟩ => ⟨row3227, checked3227⟩
  | ⟨8, _⟩ => ⟨row3228, checked3228⟩
  | ⟨9, _⟩ => ⟨row3229, checked3229⟩
  | ⟨10, _⟩ => ⟨row3230, checked3230⟩
  | ⟨11, _⟩ => ⟨row3231, checked3231⟩
  | ⟨12, _⟩ => ⟨row3232, checked3232⟩
  | ⟨13, _⟩ => ⟨row3233, checked3233⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(598979/500000), (1863369/1000000), (30999999/10000000)⟩],
    .empty⟩

theorem checked3220 : row3220.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1496241/1250000), (4560309/2500000), (3076153/1000000)⟩],
    .empty⟩

theorem checked3221 : row3221.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2389607/2000000), (3566877/2000000), (30501727/10000000)⟩],
    .empty⟩

theorem checked3222 : row3222.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1193861/1000000), (17452281/10000000), (15120791/5000000)⟩],
    .empty⟩

theorem checked3223 : row3223.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9513/8000), (17044239/10000000), (7485149/2500000)⟩],
    .empty⟩

theorem checked3224 : row3224.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11833431/10000000), (16638131/10000000), (7405501/2500000)⟩],
    .empty⟩

theorem checked3225 : row3225.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11763059/10000000), (3246387/2000000), (7321183/2500000)⟩],
    .empty⟩

theorem checked3226 : row3226.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5829443/5000000), (15817673/10000000), (28912321/10000000)⟩],
    .empty⟩

theorem checked3227 : row3227.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11566869/10000000), (7714639/5000000), (14271091/5000000)⟩],
    .empty⟩

theorem checked3228 : row3228.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11465399/10000000), (7521671/5000000), (5631477/2000000)⟩],
    .empty⟩

theorem checked3229 : row3229.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11328719/10000000), (14635341/10000000), (6934453/2500000)⟩],
    .empty⟩

theorem checked3230 : row3230.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1120899/1000000), (7127413/5000000), (27325437/10000000)⟩],
    .empty⟩

theorem checked3231 : row3231.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11021313/10000000), (13843291/10000000), (419067/156250)⟩],
    .empty⟩

theorem checked3232 : row3232.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2658217/2500000), (6727513/5000000), (6460331/2500000)⟩],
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

end Sharp.Eighteen.Projection

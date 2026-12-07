module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3056399/5000000), (2261097/1250000), (16473897/10000000)⟩],
    .empty⟩

theorem checked3360 : row3360.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(190699/312500), (17866013/10000000), (4197799/2500000)⟩],
    .empty⟩

theorem checked3361 : row3361.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3011251/5000000), (697469/400000), (17063857/10000000)⟩],
    .empty⟩

theorem checked3362 : row3362.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2982707/5000000), (1697249/1000000), (863297/500000)⟩],
    .empty⟩

theorem checked3363 : row3363.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6080947/10000000), (16532309/10000000), (17456373/10000000)⟩],
    .empty⟩

theorem checked3364 : row3364.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6156859/10000000), (1605681/1000000), (17576889/10000000)⟩],
    .empty⟩

theorem checked3365 : row3365.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(625423/1000000), (7809201/5000000), (8845137/5000000)⟩],
    .empty⟩

theorem checked3366 : row3366.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6387387/10000000), (15319597/10000000), (17937803/10000000)⟩],
    .empty⟩

theorem checked3367 : row3367.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6523163/10000000), (15083167/10000000), (4563651/2500000)⟩],
    .empty⟩

theorem checked3368 : row3368.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6647481/10000000), (7414247/5000000), (3707159/2000000)⟩],
    .empty⟩

theorem checked3369 : row3369.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6731413/10000000), (363183/250000), (18755031/10000000)⟩],
    .empty⟩

theorem checked3370 : row3370.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6830029/10000000), (2847717/2000000), (4740927/2500000)⟩],
    .empty⟩

theorem checked3371 : row3371.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3372 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1382939/2000000), (13937673/10000000), (19135473/10000000)⟩],
    .empty⟩

theorem checked3372 : row3372.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3373 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(68953/100000), (13600353/10000000), (9545871/5000000)⟩],
    .empty⟩

theorem checked3373 : row3373.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed240 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3360, checked3360⟩
  | ⟨1, _⟩ => ⟨row3361, checked3361⟩
  | ⟨2, _⟩ => ⟨row3362, checked3362⟩
  | ⟨3, _⟩ => ⟨row3363, checked3363⟩
  | ⟨4, _⟩ => ⟨row3364, checked3364⟩
  | ⟨5, _⟩ => ⟨row3365, checked3365⟩
  | ⟨6, _⟩ => ⟨row3366, checked3366⟩
  | ⟨7, _⟩ => ⟨row3367, checked3367⟩
  | ⟨8, _⟩ => ⟨row3368, checked3368⟩
  | ⟨9, _⟩ => ⟨row3369, checked3369⟩
  | ⟨10, _⟩ => ⟨row3370, checked3370⟩
  | ⟨11, _⟩ => ⟨row3371, checked3371⟩
  | ⟨12, _⟩ => ⟨row3372, checked3372⟩
  | ⟨13, _⟩ => ⟨row3373, checked3373⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

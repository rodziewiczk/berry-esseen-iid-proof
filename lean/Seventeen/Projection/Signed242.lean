module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3453291/5000000), (18745199/10000000), (7626709/5000000)⟩],
    .empty⟩

theorem checked3388 : row3388.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6952491/10000000), (1164989/625000), (3906443/2500000)⟩],
    .empty⟩

theorem checked3389 : row3389.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6875233/10000000), (3648599/2000000), (637311/400000)⟩],
    .empty⟩

theorem checked3390 : row3390.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6795079/10000000), (17840389/10000000), (16204633/10000000)⟩],
    .empty⟩

theorem checked3391 : row3391.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6741097/10000000), (109181/62500), (8232807/5000000)⟩],
    .empty⟩

theorem checked3392 : row3392.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(168459/250000), (8661373/5000000), (16925803/10000000)⟩],
    .empty⟩

theorem checked3393 : row3393.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(336447/500000), (17141657/10000000), (17341053/10000000)⟩],
    .empty⟩

theorem checked3394 : row3394.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3453439/5000000), (16967113/10000000), (3550327/2000000)⟩],
    .empty⟩

theorem checked3395 : row3395.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7049323/10000000), (16747421/10000000), (18104949/10000000)⟩],
    .empty⟩

theorem checked3396 : row3396.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(718293/1000000), (16509259/10000000), (3685211/2000000)⟩,
     ⟨(4546451/10000000), (1779471/2000000), (5410247/5000000)⟩],
    .empty⟩

theorem checked3397 : row3397.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1833681/2500000), (1017497/625000), (9369623/5000000)⟩,
     ⟨(4580379/10000000), (8696133/10000000), (10811803/10000000)⟩],
    .empty⟩

theorem checked3398 : row3398.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(297893/400000), (16007019/10000000), (9496811/5000000)⟩,
     ⟨(4605253/10000000), (848659/1000000), (2154619/2000000)⟩],
    .empty⟩

theorem checked3399 : row3399.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7548037/10000000), (15717791/10000000), (9606973/5000000)⟩,
     ⟨(4622339/10000000), (8272271/10000000), (10709631/10000000)⟩],
    .empty⟩

theorem checked3400 : row3400.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3787281/5000000), (3846511/2500000), (19289179/10000000)⟩,
     ⟨(2301109/5000000), (8046473/10000000), (10514531/10000000)⟩],
    .empty⟩

theorem checked3401 : row3401.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed242 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3388, checked3388⟩
  | ⟨1, _⟩ => ⟨row3389, checked3389⟩
  | ⟨2, _⟩ => ⟨row3390, checked3390⟩
  | ⟨3, _⟩ => ⟨row3391, checked3391⟩
  | ⟨4, _⟩ => ⟨row3392, checked3392⟩
  | ⟨5, _⟩ => ⟨row3393, checked3393⟩
  | ⟨6, _⟩ => ⟨row3394, checked3394⟩
  | ⟨7, _⟩ => ⟨row3395, checked3395⟩
  | ⟨8, _⟩ => ⟨row3396, checked3396⟩
  | ⟨9, _⟩ => ⟨row3397, checked3397⟩
  | ⟨10, _⟩ => ⟨row3398, checked3398⟩
  | ⟨11, _⟩ => ⟨row3399, checked3399⟩
  | ⟨12, _⟩ => ⟨row3400, checked3400⟩
  | ⟨13, _⟩ => ⟨row3401, checked3401⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

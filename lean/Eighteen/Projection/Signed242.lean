module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6409109/10000000), (3726589/2000000), (3783047/2500000)⟩],
    .empty⟩

theorem checked3388 : row3388.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1289803/2000000), (2315699/1250000), (15503477/10000000)⟩],
    .empty⟩

theorem checked3389 : row3389.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1593653/2500000), (1132979/625000), (15811129/10000000)⟩],
    .empty⟩

theorem checked3390 : row3390.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393573/625000), (8861801/5000000), (8041637/5000000)⟩],
    .empty⟩

theorem checked3391 : row3391.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(624461/1000000), (8675549/5000000), (16344911/10000000)⟩],
    .empty⟩

theorem checked3392 : row3392.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3119959/5000000), (860137/500000), (16804661/10000000)⟩],
    .empty⟩

theorem checked3393 : row3393.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(249317/400000), (2127639/1250000), (17221077/10000000)⟩],
    .empty⟩

theorem checked3394 : row3394.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6399043/10000000), (8422321/5000000), (3526283/2000000)⟩],
    .empty⟩

theorem checked3395 : row3395.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1633321/2500000), (4156091/2500000), (17985769/10000000)⟩],
    .empty⟩

theorem checked3396 : row3396.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3329599/5000000), (10241/6250), (18307841/10000000)⟩],
    .empty⟩

theorem checked3397 : row3397.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212521/312500), (16154299/10000000), (4655149/2500000)⟩,
     ⟨(4258611/10000000), (860351/1000000), (10653731/10000000)⟩],
    .empty⟩

theorem checked3398 : row3398.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3453397/5000000), (7940373/5000000), (18875791/10000000)⟩,
     ⟨(4279653/10000000), (4197111/5000000), (10607657/10000000)⟩],
    .empty⟩

theorem checked3399 : row3399.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3500857/5000000), (15590899/10000000), (2387107/1250000)⟩,
     ⟨(4293399/10000000), (8180367/10000000), (10536557/10000000)⟩],
    .empty⟩

theorem checked3400 : row3400.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3401 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3514139/5000000), (7629969/5000000), (19173809/10000000)⟩],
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

end Sharp.Eighteen.Projection

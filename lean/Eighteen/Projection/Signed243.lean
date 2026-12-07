module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1698693/2500000), (18919711/10000000), (3656201/2500000)⟩],
    .empty⟩

theorem checked3402 : row3402.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6826253/10000000), (9418433/5000000), (1870769/1250000)⟩],
    .empty⟩

theorem checked3403 : row3403.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6779757/10000000), (18484707/10000000), (15307363/10000000)⟩],
    .empty⟩

theorem checked3404 : row3404.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(135061/200000), (9099099/5000000), (244859/156250)⟩],
    .empty⟩

theorem checked3405 : row3405.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6756041/10000000), (1808979/1000000), (8086539/5000000)⟩],
    .empty⟩

theorem checked3406 : row3406.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687829/2500000), (4490129/2500000), (8324197/5000000)⟩],
    .empty⟩

theorem checked3407 : row3407.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6741687/10000000), (278329/156250), (17097829/10000000)⟩],
    .empty⟩

theorem checked3408 : row3408.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(105081/156250), (17645503/10000000), (175177/100000)⟩],
    .empty⟩

theorem checked3409 : row3409.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3392597/5000000), (8717767/5000000), (17884411/10000000)⟩],
    .empty⟩

theorem checked3410 : row3410.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6937393/10000000), (8615749/5000000), (3648929/2000000)⟩,
     ⟨(580749/1250000), (9349161/10000000), (2203357/2000000)⟩],
    .empty⟩

theorem checked3411 : row3411.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7056591/10000000), (16985841/10000000), (18550319/10000000)⟩,
     ⟨(2338027/5000000), (2287881/2500000), (2749681/2500000)⟩],
    .empty⟩

theorem checked3412 : row3412.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7166749/10000000), (8361607/5000000), (4706121/2500000)⟩,
     ⟨(4699257/10000000), (8948433/10000000), (10957811/10000000)⟩],
    .empty⟩

theorem checked3413 : row3413.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290679/400000), (3288861/2000000), (3813311/2000000)⟩,
     ⟨(2357699/5000000), (874047/1000000), (10893121/10000000)⟩],
    .empty⟩

theorem checked3414 : row3414.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3667233/5000000), (2018733/1250000), (19214513/10000000)⟩,
     ⟨(4693437/10000000), (2131213/2500000), (2671359/2500000)⟩],
    .empty⟩

theorem checked3415 : row3415.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed243 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3402, checked3402⟩
  | ⟨1, _⟩ => ⟨row3403, checked3403⟩
  | ⟨2, _⟩ => ⟨row3404, checked3404⟩
  | ⟨3, _⟩ => ⟨row3405, checked3405⟩
  | ⟨4, _⟩ => ⟨row3406, checked3406⟩
  | ⟨5, _⟩ => ⟨row3407, checked3407⟩
  | ⟨6, _⟩ => ⟨row3408, checked3408⟩
  | ⟨7, _⟩ => ⟨row3409, checked3409⟩
  | ⟨8, _⟩ => ⟨row3410, checked3410⟩
  | ⟨9, _⟩ => ⟨row3411, checked3411⟩
  | ⟨10, _⟩ => ⟨row3412, checked3412⟩
  | ⟨11, _⟩ => ⟨row3413, checked3413⟩
  | ⟨12, _⟩ => ⟨row3414, checked3414⟩
  | ⟨13, _⟩ => ⟨row3415, checked3415⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

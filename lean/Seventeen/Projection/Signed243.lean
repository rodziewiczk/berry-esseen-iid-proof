module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1462871/2000000), (4756483/2500000), (14736649/10000000)⟩],
    .empty⟩

theorem checked3402 : row3402.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1469883/2000000), (18943357/10000000), (7540927/5000000)⟩],
    .empty⟩

theorem checked3403 : row3403.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1460727/2000000), (18593777/10000000), (15424283/10000000)⟩],
    .empty⟩

theorem checked3404 : row3404.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(454821/625000), (572137/312500), (7893753/5000000)⟩],
    .empty⟩

theorem checked3405 : row3405.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7282509/10000000), (18202001/10000000), (16290177/10000000)⟩],
    .empty⟩

theorem checked3406 : row3406.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3639673/5000000), (18074491/10000000), (16765751/10000000)⟩],
    .empty⟩

theorem checked3407 : row3407.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(145427/200000), (17929157/10000000), (4303949/2500000)⟩],
    .empty⟩

theorem checked3408 : row3408.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7255683/10000000), (222043/125000), (17635973/10000000)⟩],
    .empty⟩

theorem checked3409 : row3409.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7317167/10000000), (17554003/10000000), (9000851/5000000)⟩,
     ⟨(4899487/10000000), (9633733/10000000), (439089/400000)⟩],
    .empty⟩

theorem checked3410 : row3410.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7480327/10000000), (3470371/2000000), (18362329/10000000)⟩,
     ⟨(2497041/5000000), (9445559/10000000), (349349/312500)⟩],
    .empty⟩

theorem checked3411 : row3411.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(59428/78125), (427669/250000), (2333391/1250000)⟩,
     ⟨(5029207/10000000), (9248167/10000000), (11169777/10000000)⟩],
    .empty⟩

theorem checked3412 : row3412.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1544729/2000000), (8422351/5000000), (9470241/5000000)⟩,
     ⟨(1264281/2500000), (4522569/5000000), (2227609/2000000)⟩],
    .empty⟩

theorem checked3413 : row3413.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1957491/2500000), (4141591/2500000), (9590903/5000000)⟩,
     ⟨(5077593/10000000), (2209263/2500000), (2770773/2500000)⟩],
    .empty⟩

theorem checked3414 : row3414.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3415 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(61731/78125), (1627249/1000000), (77317/40000)⟩,
     ⟨(5037607/10000000), (8620897/10000000), (10817231/10000000)⟩],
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

end Sharp.Seventeen.Projection

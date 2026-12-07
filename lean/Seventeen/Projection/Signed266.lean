module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10716837/10000000), (154712/78125), (13253927/5000000)⟩],
    .empty⟩

theorem checked3724 : row3724.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5407923/5000000), (19314181/10000000), (13234649/5000000)⟩],
    .empty⟩

theorem checked3725 : row3725.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(339521/312500), (18774417/10000000), (1318101/500000)⟩],
    .empty⟩

theorem checked3726 : row3726.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(341329/312500), (18259081/10000000), (2623609/1000000)⟩],
    .empty⟩

theorem checked3727 : row3727.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10927391/10000000), (17711963/10000000), (26044657/10000000)⟩],
    .empty⟩

theorem checked3728 : row3728.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(87309/80000), (4291423/2500000), (6454267/2500000)⟩],
    .empty⟩

theorem checked3729 : row3729.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5439511/5000000), (16618947/10000000), (6388351/2500000)⟩],
    .empty⟩

theorem checked3730 : row3730.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10821759/10000000), (8035311/5000000), (5050783/2000000)⟩],
    .empty⟩

theorem checked3731 : row3731.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5373191/5000000), (3106889/2000000), (24923531/10000000)⟩],
    .empty⟩

theorem checked3732 : row3732.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10649479/10000000), (15008027/10000000), (24560953/10000000)⟩],
    .empty⟩

theorem checked3733 : row3733.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10507497/10000000), (14460553/10000000), (24149607/10000000)⟩],
    .empty⟩

theorem checked3734 : row3734.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(518689/500000), (2787861/2000000), (23730699/10000000)⟩],
    .empty⟩

theorem checked3735 : row3735.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2548903/2500000), (6698849/5000000), (186123/80000)⟩],
    .empty⟩

theorem checked3736 : row3736.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9794489/10000000), (12865873/10000000), (11169277/5000000)⟩],
    .empty⟩

theorem checked3737 : row3737.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed266 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3724, checked3724⟩
  | ⟨1, _⟩ => ⟨row3725, checked3725⟩
  | ⟨2, _⟩ => ⟨row3726, checked3726⟩
  | ⟨3, _⟩ => ⟨row3727, checked3727⟩
  | ⟨4, _⟩ => ⟨row3728, checked3728⟩
  | ⟨5, _⟩ => ⟨row3729, checked3729⟩
  | ⟨6, _⟩ => ⟨row3730, checked3730⟩
  | ⟨7, _⟩ => ⟨row3731, checked3731⟩
  | ⟨8, _⟩ => ⟨row3732, checked3732⟩
  | ⟨9, _⟩ => ⟨row3733, checked3733⟩
  | ⟨10, _⟩ => ⟨row3734, checked3734⟩
  | ⟨11, _⟩ => ⟨row3735, checked3735⟩
  | ⟨12, _⟩ => ⟨row3736, checked3736⟩
  | ⟨13, _⟩ => ⟨row3737, checked3737⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

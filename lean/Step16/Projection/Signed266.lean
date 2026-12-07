module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(463431/400000), (19975443/10000000), (533391/200000)⟩],
    .empty⟩

theorem checked3724 : row3724.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11698607/10000000), (4869419/2500000), (13322031/5000000)⟩],
    .empty⟩

theorem checked3725 : row3725.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2939101/2500000), (9467779/5000000), (26549087/10000000)⟩],
    .empty⟩

theorem checked3726 : row3726.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11826621/10000000), (575613/312500), (26437651/10000000)⟩],
    .empty⟩

theorem checked3727 : row3727.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11838077/10000000), (1786977/1000000), (5251889/2000000)⟩],
    .empty⟩

theorem checked3728 : row3728.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5932107/5000000), (17349941/10000000), (5214039/2000000)⟩],
    .empty⟩

theorem checked3729 : row3729.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1479349/1250000), (16800827/10000000), (25820947/10000000)⟩],
    .empty⟩

theorem checked3730 : row3730.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11783733/10000000), (1625209/1000000), (12768983/5000000)⟩],
    .empty⟩

theorem checked3731 : row3731.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(731787/625000), (15705033/10000000), (6305249/2500000)⟩],
    .empty⟩

theorem checked3732 : row3732.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(463221/400000), (7574697/5000000), (6212783/2500000)⟩],
    .empty⟩

theorem checked3733 : row3733.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5733711/5000000), (14624693/10000000), (2447723/1000000)⟩],
    .empty⟩

theorem checked3734 : row3734.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2266969/2000000), (7051397/5000000), (12038019/5000000)⟩],
    .empty⟩

theorem checked3735 : row3735.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3736 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11150039/10000000), (1694611/1250000), (11812801/5000000)⟩],
    .empty⟩

theorem checked3736 : row3736.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3737 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10730419/10000000), (650981/500000), (1420537/625000)⟩],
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

end Sharp.Step16.Projection

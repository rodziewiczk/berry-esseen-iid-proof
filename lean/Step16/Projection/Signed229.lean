module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14692167/10000000), (9362511/5000000), (6550973/2000000)⟩],
    .empty⟩

theorem checked3206 : row3206.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14690459/10000000), (18392403/10000000), (812503/250000)⟩],
    .empty⟩

theorem checked3207 : row3207.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7322407/5000000), (9006109/5000000), (32205859/10000000)⟩],
    .empty⟩

theorem checked3208 : row3208.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7292603/5000000), (2203821/1250000), (1594707/500000)⟩],
    .empty⟩

theorem checked3209 : row3209.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3629113/2500000), (1725173/1000000), (31568881/10000000)⟩],
    .empty⟩

theorem checked3210 : row3210.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14434403/10000000), (4218029/2500000), (31227639/10000000)⟩],
    .empty⟩

theorem checked3211 : row3211.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14343517/10000000), (2061951/1250000), (1929623/625000)⟩],
    .empty⟩

theorem checked3212 : row3212.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14241999/10000000), (16129721/10000000), (7626751/2500000)⟩],
    .empty⟩

theorem checked3213 : row3213.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14098279/10000000), (3935837/2500000), (15052621/5000000)⟩],
    .empty⟩

theorem checked3214 : row3214.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13959787/10000000), (7685609/5000000), (29701913/10000000)⟩],
    .empty⟩

theorem checked3215 : row3215.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13830829/10000000), (15016721/10000000), (2930023/1000000)⟩],
    .empty⟩

theorem checked3216 : row3216.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2729359/2000000), (3656633/2500000), (7213943/2500000)⟩],
    .empty⟩

theorem checked3217 : row3217.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13448803/10000000), (114213/80000), (1770931/625000)⟩],
    .empty⟩

theorem checked3218 : row3218.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12987429/10000000), (13893349/10000000), (2736163/1000000)⟩],
    .empty⟩

theorem checked3219 : row3219.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed229 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3206, checked3206⟩
  | ⟨1, _⟩ => ⟨row3207, checked3207⟩
  | ⟨2, _⟩ => ⟨row3208, checked3208⟩
  | ⟨3, _⟩ => ⟨row3209, checked3209⟩
  | ⟨4, _⟩ => ⟨row3210, checked3210⟩
  | ⟨5, _⟩ => ⟨row3211, checked3211⟩
  | ⟨6, _⟩ => ⟨row3212, checked3212⟩
  | ⟨7, _⟩ => ⟨row3213, checked3213⟩
  | ⟨8, _⟩ => ⟨row3214, checked3214⟩
  | ⟨9, _⟩ => ⟨row3215, checked3215⟩
  | ⟨10, _⟩ => ⟨row3216, checked3216⟩
  | ⟨11, _⟩ => ⟨row3217, checked3217⟩
  | ⟨12, _⟩ => ⟨row3218, checked3218⟩
  | ⟨13, _⟩ => ⟨row3219, checked3219⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

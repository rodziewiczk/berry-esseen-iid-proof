module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1589927/1000000), (9450851/5000000), (32901659/10000000)⟩],
    .empty⟩

theorem checked3206 : row3206.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3974501/2500000), (3713597/2000000), (32645883/10000000)⟩],
    .empty⟩

theorem checked3207 : row3207.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15847179/10000000), (18184837/10000000), (646981/200000)⟩],
    .empty⟩

theorem checked3208 : row3208.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3945191/2500000), (4449929/2500000), (16017203/5000000)⟩],
    .empty⟩

theorem checked3209 : row3209.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(49079/31250), (17417977/10000000), (15853377/5000000)⟩],
    .empty⟩

theorem checked3210 : row3210.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15614953/10000000), (851749/500000), (6272557/2000000)⟩],
    .empty⟩

theorem checked3211 : row3211.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3878959/2500000), (130122/78125), (31006877/10000000)⟩],
    .empty⟩

theorem checked3212 : row3212.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7702681/5000000), (8140579/5000000), (30637747/10000000)⟩],
    .empty⟩

theorem checked3213 : row3213.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(762067/500000), (15885773/10000000), (15114267/5000000)⟩],
    .empty⟩

theorem checked3214 : row3214.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1886179/1250000), (3877397/2500000), (29821989/10000000)⟩,
     ⟨(2049119/2000000), (547927/500000), (9204681/5000000)⟩],
    .empty⟩

theorem checked3215 : row3215.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2989943/2000000), (7576239/5000000), (14709193/5000000)⟩,
     ⟨(5085283/5000000), (428261/400000), (362723/200000)⟩],
    .empty⟩

theorem checked3216 : row3216.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3687029/2500000), (14757629/10000000), (28970249/10000000)⟩,
     ⟨(504993/500000), (10449159/10000000), (446987/250000)⟩],
    .empty⟩

theorem checked3217 : row3217.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14534637/10000000), (2881029/2000000), (2844777/1000000)⟩,
     ⟨(9997821/10000000), (1019223/1000000), (1754699/1000000)⟩],
    .empty⟩

theorem checked3218 : row3218.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3219 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(14036647/10000000), (2803449/2000000), (429249/156250)⟩],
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

end Sharp.Step15.Projection

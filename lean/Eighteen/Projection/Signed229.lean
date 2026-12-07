module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12763791/10000000), (18446717/10000000), (16258217/5000000)⟩],
    .empty⟩

theorem checked3206 : row3206.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3189109/2500000), (18120851/10000000), (32252067/10000000)⟩],
    .empty⟩

theorem checked3207 : row3207.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(794579/625000), (3549059/2000000), (31950153/10000000)⟩],
    .empty⟩

theorem checked3208 : row3208.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12658203/10000000), (17368983/10000000), (31630777/10000000)⟩],
    .empty⟩

theorem checked3209 : row3209.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2518791/2000000), (4248663/2500000), (31296639/10000000)⟩],
    .empty⟩

theorem checked3210 : row3210.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3129603/2500000), (3324041/2000000), (30946541/10000000)⟩],
    .empty⟩

theorem checked3211 : row3211.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(497363/400000), (8126331/5000000), (6116583/2000000)⟩],
    .empty⟩

theorem checked3212 : row3212.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2463111/2000000), (3174451/2000000), (30186087/10000000)⟩],
    .empty⟩

theorem checked3213 : row3213.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12212517/10000000), (15516697/10000000), (14897863/5000000)⟩],
    .empty⟩

theorem checked3214 : row3214.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6048293/5000000), (1894867/1250000), (3673711/1250000)⟩],
    .empty⟩

theorem checked3215 : row3215.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5978131/5000000), (115532/78125), (28959223/10000000)⟩],
    .empty⟩

theorem checked3216 : row3216.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11814163/10000000), (7212697/5000000), (14261207/5000000)⟩],
    .empty⟩

theorem checked3217 : row3217.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11592877/10000000), (14046521/10000000), (13973371/5000000)⟩],
    .empty⟩

theorem checked3218 : row3218.check Seed.band07.val.rho (Seed.band07.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11198809/10000000), (3421107/2500000), (2696921/1000000)⟩],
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

end Sharp.Eighteen.Projection

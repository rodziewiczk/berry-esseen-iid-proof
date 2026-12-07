module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4768291/5000000), (18896539/10000000), (2493089/1000000)⟩],
    .empty⟩

theorem checked3276 : row3276.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149861/156250), (9225203/5000000), (12446771/5000000)⟩],
    .empty⟩

theorem checked3277 : row3277.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4829103/5000000), (17990693/10000000), (12421209/5000000)⟩],
    .empty⟩

theorem checked3278 : row3278.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9709271/10000000), (3505591/2000000), (24754461/10000000)⟩],
    .empty⟩

theorem checked3279 : row3279.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4858033/5000000), (17035577/10000000), (1230397/500000)⟩],
    .empty⟩

theorem checked3280 : row3280.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9734347/10000000), (8284441/5000000), (12225673/5000000)⟩],
    .empty⟩

theorem checked3281 : row3281.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4853371/5000000), (2009067/1250000), (12119233/5000000)⟩],
    .empty⟩

theorem checked3282 : row3282.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9664681/10000000), (7788881/5000000), (11998421/5000000)⟩],
    .empty⟩

theorem checked3283 : row3283.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4802581/5000000), (15089063/10000000), (23725211/10000000)⟩],
    .empty⟩

theorem checked3284 : row3284.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2382887/2500000), (182669/125000), (366053/156250)⟩],
    .empty⟩

theorem checked3285 : row3285.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4721361/5000000), (3534807/2500000), (11551719/5000000)⟩],
    .empty⟩

theorem checked3286 : row3286.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9311443/10000000), (6820383/5000000), (4546451/2000000)⟩],
    .empty⟩

theorem checked3287 : row3287.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4592069/5000000), (13161859/10000000), (22352053/10000000)⟩],
    .empty⟩

theorem checked3288 : row3288.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8858529/10000000), (12674921/10000000), (21549087/10000000)⟩],
    .empty⟩

theorem checked3289 : row3289.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed234 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3276, checked3276⟩
  | ⟨1, _⟩ => ⟨row3277, checked3277⟩
  | ⟨2, _⟩ => ⟨row3278, checked3278⟩
  | ⟨3, _⟩ => ⟨row3279, checked3279⟩
  | ⟨4, _⟩ => ⟨row3280, checked3280⟩
  | ⟨5, _⟩ => ⟨row3281, checked3281⟩
  | ⟨6, _⟩ => ⟨row3282, checked3282⟩
  | ⟨7, _⟩ => ⟨row3283, checked3283⟩
  | ⟨8, _⟩ => ⟨row3284, checked3284⟩
  | ⟨9, _⟩ => ⟨row3285, checked3285⟩
  | ⟨10, _⟩ => ⟨row3286, checked3286⟩
  | ⟨11, _⟩ => ⟨row3287, checked3287⟩
  | ⟨12, _⟩ => ⟨row3288, checked3288⟩
  | ⟨13, _⟩ => ⟨row3289, checked3289⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

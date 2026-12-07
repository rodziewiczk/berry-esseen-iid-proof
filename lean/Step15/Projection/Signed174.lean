module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6100733/10000000), (17012413/10000000), (17011019/10000000)⟩],
    .empty⟩

theorem checked2436 : row2436.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6147159/10000000), (16753333/10000000), (8581419/5000000)⟩],
    .empty⟩

theorem checked2437 : row2437.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3131597/5000000), (4103647/2500000), (4333893/2500000)⟩],
    .empty⟩

theorem checked2438 : row2438.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6322321/10000000), (801121/500000), (17430919/10000000)⟩],
    .empty⟩

theorem checked2439 : row2439.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6373959/10000000), (3125507/2000000), (3499831/2000000)⟩],
    .empty⟩

theorem checked2440 : row2440.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1604379/2500000), (15230357/10000000), (140327/80000)⟩],
    .empty⟩

theorem checked2441 : row2441.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3226251/5000000), (3707827/2500000), (3511343/2000000)⟩],
    .empty⟩

theorem checked2442 : row2442.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6478523/10000000), (7215407/5000000), (17547341/10000000)⟩],
    .empty⟩

theorem checked2443 : row2443.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(259811/400000), (3507327/2500000), (17513443/10000000)⟩],
    .empty⟩

theorem checked2444 : row2444.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6480223/10000000), (13614841/10000000), (8718077/5000000)⟩],
    .empty⟩

theorem checked2445 : row2445.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6561113/10000000), (13399771/10000000), (17601189/10000000)⟩,
     ⟨(3742931/10000000), (7225703/10000000), (1957797/2000000)⟩],
    .empty⟩

theorem checked2446 : row2446.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(206357/312500), (13150851/10000000), (17717311/10000000)⟩,
     ⟨(3768091/10000000), (7055283/10000000), (9770003/10000000)⟩],
    .empty⟩

theorem checked2447 : row2447.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2448 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6666583/10000000), (12926561/10000000), (4459107/2500000)⟩],
    .empty⟩

theorem checked2448 : row2448.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2449 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3309973/5000000), (12664021/10000000), (17723619/10000000)⟩],
    .empty⟩

theorem checked2449 : row2449.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed174 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2436, checked2436⟩
  | ⟨1, _⟩ => ⟨row2437, checked2437⟩
  | ⟨2, _⟩ => ⟨row2438, checked2438⟩
  | ⟨3, _⟩ => ⟨row2439, checked2439⟩
  | ⟨4, _⟩ => ⟨row2440, checked2440⟩
  | ⟨5, _⟩ => ⟨row2441, checked2441⟩
  | ⟨6, _⟩ => ⟨row2442, checked2442⟩
  | ⟨7, _⟩ => ⟨row2443, checked2443⟩
  | ⟨8, _⟩ => ⟨row2444, checked2444⟩
  | ⟨9, _⟩ => ⟨row2445, checked2445⟩
  | ⟨10, _⟩ => ⟨row2446, checked2446⟩
  | ⟨11, _⟩ => ⟨row2447, checked2447⟩
  | ⟨12, _⟩ => ⟨row2448, checked2448⟩
  | ⟨13, _⟩ => ⟨row2449, checked2449⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

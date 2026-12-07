module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(707183/1250000), (1646729/1000000), (15553571/10000000)⟩],
    .empty⟩

theorem checked2450 : row2450.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5685833/10000000), (16479473/10000000), (15738543/10000000)⟩],
    .empty⟩

theorem checked2451 : row2451.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5620549/10000000), (3225609/2000000), (7963307/5000000)⟩],
    .empty⟩

theorem checked2452 : row2452.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(174903/312500), (15742237/10000000), (2007029/1250000)⟩],
    .empty⟩

theorem checked2453 : row2453.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2825113/5000000), (7676481/5000000), (8079449/5000000)⟩],
    .empty⟩

theorem checked2454 : row2454.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(715839/1250000), (2998323/2000000), (3252971/2000000)⟩],
    .empty⟩

theorem checked2455 : row2455.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(230627/400000), (1459681/1000000), (16314697/10000000)⟩],
    .empty⟩

theorem checked2456 : row2456.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(579669/1000000), (7101727/5000000), (16339209/10000000)⟩],
    .empty⟩

theorem checked2457 : row2457.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1174937/2000000), (13910099/10000000), (16447279/10000000)⟩],
    .empty⟩

theorem checked2458 : row2458.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(296977/500000), (273517/200000), (16634017/10000000)⟩],
    .empty⟩

theorem checked2459 : row2459.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6026653/10000000), (1682707/1250000), (4206409/2500000)⟩],
    .empty⟩

theorem checked2460 : row2460.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6105523/10000000), (13236859/10000000), (132758/78125)⟩,
     ⟨(1690141/5000000), (6802953/10000000), (9183791/10000000)⟩],
    .empty⟩

theorem checked2461 : row2461.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2462 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1536501/2500000), (6486593/5000000), (2138517/1250000)⟩],
    .empty⟩

theorem checked2462 : row2462.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2463 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1515987/2500000), (6369019/5000000), (3368169/2000000)⟩],
    .empty⟩

theorem checked2463 : row2463.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed175 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2450, checked2450⟩
  | ⟨1, _⟩ => ⟨row2451, checked2451⟩
  | ⟨2, _⟩ => ⟨row2452, checked2452⟩
  | ⟨3, _⟩ => ⟨row2453, checked2453⟩
  | ⟨4, _⟩ => ⟨row2454, checked2454⟩
  | ⟨5, _⟩ => ⟨row2455, checked2455⟩
  | ⟨6, _⟩ => ⟨row2456, checked2456⟩
  | ⟨7, _⟩ => ⟨row2457, checked2457⟩
  | ⟨8, _⟩ => ⟨row2458, checked2458⟩
  | ⟨9, _⟩ => ⟨row2459, checked2459⟩
  | ⟨10, _⟩ => ⟨row2460, checked2460⟩
  | ⟨11, _⟩ => ⟨row2461, checked2461⟩
  | ⟨12, _⟩ => ⟨row2462, checked2462⟩
  | ⟨13, _⟩ => ⟨row2463, checked2463⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

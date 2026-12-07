module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(236891/500000), (16162433/10000000), (15241443/10000000)⟩],
    .empty⟩

theorem checked2450 : row2450.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2381361/5000000), (2022231/1250000), (1928869/1250000)⟩],
    .empty⟩

theorem checked2451 : row2451.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235093/500000), (15822957/10000000), (15619879/10000000)⟩],
    .empty⟩

theorem checked2452 : row2452.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2341801/5000000), (3859267/2500000), (15753647/10000000)⟩],
    .empty⟩

theorem checked2453 : row2453.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4730629/10000000), (15047633/10000000), (3172047/2000000)⟩],
    .empty⟩

theorem checked2454 : row2454.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4794461/10000000), (14682581/10000000), (15966489/10000000)⟩],
    .empty⟩

theorem checked2455 : row2455.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(301803/625000), (14287477/10000000), (800991/500000)⟩],
    .empty⟩

theorem checked2456 : row2456.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(971249/2000000), (1389379/1000000), (16047587/10000000)⟩],
    .empty⟩

theorem checked2457 : row2457.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2462263/5000000), (13600237/10000000), (16158703/10000000)⟩],
    .empty⟩

theorem checked2458 : row2458.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2492403/5000000), (13368109/10000000), (16350677/10000000)⟩],
    .empty⟩

theorem checked2459 : row2459.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2530559/5000000), (13152581/10000000), (4136009/2500000)⟩],
    .empty⟩

theorem checked2460 : row2460.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5130191/10000000), (3232717/2500000), (8356489/5000000)⟩],
    .empty⟩

theorem checked2461 : row2461.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1292257/2500000), (6338483/5000000), (16832687/10000000)⟩],
    .empty⟩

theorem checked2462 : row2462.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2463 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2548349/5000000), (388773/312500), (16563439/10000000)⟩],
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

end Sharp.Seventeen.Projection

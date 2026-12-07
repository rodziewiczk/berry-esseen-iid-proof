module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4385229/10000000), (16046717/10000000), (15122887/10000000)⟩],
    .empty⟩

theorem checked2450 : row2450.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4408699/10000000), (8031689/5000000), (15314153/10000000)⟩],
    .empty⟩

theorem checked2451 : row2451.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4350043/10000000), (3926771/2500000), (15503363/10000000)⟩],
    .empty⟩

theorem checked2452 : row2452.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4333813/10000000), (306423/200000), (7819369/5000000)⟩],
    .empty⟩

theorem checked2453 : row2453.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(547277/1250000), (7465819/5000000), (7873423/5000000)⟩],
    .empty⟩

theorem checked2454 : row2454.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1109293/2500000), (2913017/2000000), (15853169/10000000)⟩],
    .empty⟩

theorem checked2455 : row2455.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1117413/2500000), (3542463/2500000), (3181571/2000000)⟩],
    .empty⟩

theorem checked2456 : row2456.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2247769/5000000), (13776021/10000000), (3187377/2000000)⟩],
    .empty⟩

theorem checked2457 : row2457.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4559817/10000000), (13482367/10000000), (1604917/1000000)⟩],
    .empty⟩

theorem checked2458 : row2458.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2308923/5000000), (13251099/10000000), (16243211/10000000)⟩],
    .empty⟩

theorem checked2459 : row2459.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(586213/1250000), (6517609/5000000), (8218619/5000000)⟩],
    .empty⟩

theorem checked2460 : row2460.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4754739/10000000), (6408729/5000000), (16606777/10000000)⟩],
    .empty⟩

theorem checked2461 : row2461.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(239627/500000), (12564459/10000000), (16728301/10000000)⟩],
    .empty⟩

theorem checked2462 : row2462.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(944851/2000000), (12327799/10000000), (16458287/10000000)⟩],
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

end Sharp.Eighteen.Projection

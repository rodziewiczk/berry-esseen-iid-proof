module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(906397/2500000), (421381/312500), (6378827/5000000)⟩],
    .empty⟩

theorem checked630 : row630.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3608401/10000000), (6698521/5000000), (12803947/10000000)⟩],
    .empty⟩

theorem checked631 : row631.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3573939/10000000), (2646331/2000000), (401433/312500)⟩],
    .empty⟩

theorem checked632 : row632.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(88487/250000), (6532979/5000000), (6441697/5000000)⟩],
    .empty⟩

theorem checked633 : row633.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(879607/2500000), (2579997/2000000), (516663/400000)⟩],
    .empty⟩

theorem checked634 : row634.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1762797/5000000), (12733769/10000000), (12945417/10000000)⟩,
     ⟨(111637/500000), (6749141/10000000), (1499077/2000000)⟩],
    .empty⟩

theorem checked635 : row635.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(141279/400000), (12567343/10000000), (12969941/10000000)⟩,
     ⟨(2233113/10000000), (3326161/5000000), (58873/78125)⟩],
    .empty⟩

theorem checked636 : row636.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350491/1000000), (12355791/10000000), (12946097/10000000)⟩,
     ⟨(279087/1250000), (327599/500000), (7568913/10000000)⟩],
    .empty⟩

theorem checked637 : row637.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3509617/10000000), (12188927/10000000), (12962209/10000000)⟩,
     ⟨(446279/2000000), (258181/400000), (7596271/10000000)⟩],
    .empty⟩

theorem checked638 : row638.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3513441/10000000), (12021953/10000000), (12974071/10000000)⟩,
     ⟨(556081/2500000), (6356787/10000000), (3793963/5000000)⟩],
    .empty⟩

theorem checked639 : row639.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(879089/2500000), (2370981/2000000), (811357/625000)⟩,
     ⟨(277103/1250000), (782351/1250000), (3788681/5000000)⟩],
    .empty⟩

theorem checked640 : row640.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(703667/2000000), (5843909/5000000), (12985163/10000000)⟩,
     ⟨(2208881/10000000), (1540157/2500000), (94557/125000)⟩],
    .empty⟩

theorem checked641 : row641.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1759681/5000000), (11522129/10000000), (1298447/1000000)⟩,
     ⟨(440097/2000000), (3031697/5000000), (943689/1250000)⟩],
    .empty⟩

theorem checked642 : row642.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1760241/5000000), (5699677/5000000), (3236057/2500000)⟩,
     ⟨(27491/125000), (5993591/10000000), (937041/1250000)⟩],
    .empty⟩

theorem checked643 : row643.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed045 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row630, checked630⟩
  | ⟨1, _⟩ => ⟨row631, checked631⟩
  | ⟨2, _⟩ => ⟨row632, checked632⟩
  | ⟨3, _⟩ => ⟨row633, checked633⟩
  | ⟨4, _⟩ => ⟨row634, checked634⟩
  | ⟨5, _⟩ => ⟨row635, checked635⟩
  | ⟨6, _⟩ => ⟨row636, checked636⟩
  | ⟨7, _⟩ => ⟨row637, checked637⟩
  | ⟨8, _⟩ => ⟨row638, checked638⟩
  | ⟨9, _⟩ => ⟨row639, checked639⟩
  | ⟨10, _⟩ => ⟨row640, checked640⟩
  | ⟨11, _⟩ => ⟨row641, checked641⟩
  | ⟨12, _⟩ => ⟨row642, checked642⟩
  | ⟨13, _⟩ => ⟨row643, checked643⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

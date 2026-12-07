module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(758107/2500000), (1321673/1000000), (12484627/10000000)⟩],
    .empty⟩

theorem checked630 : row630.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1508683/5000000), (6564959/5000000), (3133063/2500000)⟩],
    .empty⟩

theorem checked631 : row631.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1493559/5000000), (12964249/10000000), (6287733/5000000)⟩],
    .empty⟩

theorem checked632 : row632.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956877/10000000), (12798259/10000000), (6307139/5000000)⟩],
    .empty⟩

theorem checked633 : row633.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(734339/2500000), (12631983/10000000), (6324351/5000000)⟩],
    .empty⟩

theorem checked634 : row634.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1471853/5000000), (6232727/5000000), (3169689/2500000)⟩],
    .empty⟩

theorem checked635 : row635.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(589873/2000000), (6149353/5000000), (6352229/5000000)⟩],
    .empty⟩

theorem checked636 : row636.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2929899/10000000), (1209253/1000000), (6343699/5000000)⟩],
    .empty⟩

theorem checked637 : row637.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2934087/10000000), (11925331/10000000), (3176151/2500000)⟩],
    .empty⟩

theorem checked638 : row638.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(47/160), (2351603/2000000), (12717527/10000000)⟩],
    .empty⟩

theorem checked639 : row639.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2940113/10000000), (5795309/5000000), (6363097/5000000)⟩,
     ⟨(1869369/10000000), (6088767/10000000), (3679893/5000000)⟩],
    .empty⟩

theorem checked640 : row640.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1470953/5000000), (5711589/5000000), (3182659/2500000)⟩,
     ⟨(1862157/10000000), (46814/78125), (7346187/10000000)⟩],
    .empty⟩

theorem checked641 : row641.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1471431/5000000), (351863/312500), (12730899/10000000)⟩,
     ⟨(463641/2500000), (1179243/2000000), (3665187/5000000)⟩],
    .empty⟩

theorem checked642 : row642.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row643 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2943777/10000000), (11142193/10000000), (2538219/2000000)⟩],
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

end Sharp.Seventeen.Projection

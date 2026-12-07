module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350857/1250000), (13117481/10000000), (12383267/10000000)⟩],
    .empty⟩

theorem checked630 : row630.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2792671/10000000), (13030799/10000000), (12431399/10000000)⟩],
    .empty⟩

theorem checked631 : row631.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(552833/2000000), (100508/78125), (12475109/10000000)⟩],
    .empty⟩

theorem checked632 : row632.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(683917/2500000), (507957/400000), (6257203/5000000)⟩],
    .empty⟩

theorem checked633 : row633.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(543373/2000000), (1566567/1250000), (1568663/1250000)⟩],
    .empty⟩

theorem checked634 : row634.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2722873/10000000), (1236589/1000000), (628991/500000)⟩],
    .empty⟩

theorem checked635 : row635.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2728229/10000000), (6099511/5000000), (3151493/2500000)⟩],
    .empty⟩

theorem checked636 : row636.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(84733/312500), (11995041/10000000), (2518327/2000000)⟩],
    .empty⟩

theorem checked637 : row637.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(108617/400000), (5913859/5000000), (6304629/5000000)⟩],
    .empty⟩

theorem checked638 : row638.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2718663/10000000), (2915069/2500000), (2524517/2000000)⟩],
    .empty⟩

theorem checked639 : row639.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(680287/2500000), (718297/625000), (3157911/2500000)⟩],
    .empty⟩

theorem checked640 : row640.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2722859/10000000), (11325181/10000000), (6318233/5000000)⟩],
    .empty⟩

theorem checked641 : row641.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row642 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2723781/10000000), (2791483/2500000), (2527419/2000000)⟩],
    .empty⟩

theorem checked642 : row642.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row643 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2724617/10000000), (5524239/5000000), (12597451/10000000)⟩],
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

end Sharp.Eighteen.Projection

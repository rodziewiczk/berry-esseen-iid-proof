module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(412619/1250000), (6668561/5000000), (12607549/10000000)⟩],
    .empty⟩

theorem checked630 : row630.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3284897/10000000), (13250157/10000000), (12654569/10000000)⟩],
    .empty⟩

theorem checked631 : row631.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3252679/10000000), (1635577/1250000), (1269719/1000000)⟩],
    .empty⟩

theorem checked632 : row632.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3220467/10000000), (322969/250000), (12735423/10000000)⟩],
    .empty⟩

theorem checked633 : row633.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1600097/5000000), (6376311/5000000), (6384641/5000000)⟩],
    .empty⟩

theorem checked634 : row634.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(200433/625000), (2517247/2000000), (2559757/2000000)⟩],
    .empty⟩

theorem checked635 : row635.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1606463/5000000), (6209817/5000000), (801497/625000)⟩],
    .empty⟩

theorem checked636 : row636.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(31901/100000), (12210951/10000000), (12803747/10000000)⟩],
    .empty⟩

theorem checked637 : row637.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3194533/10000000), (12043903/10000000), (1602557/1250000)⟩,
     ⟨(408131/2000000), (6358701/10000000), (7476443/10000000)⟩],
    .empty⟩

theorem checked638 : row638.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(159907/500000), (5938371/5000000), (100257/78125)⟩,
     ⟨(2033881/10000000), (3130713/5000000), (3733809/5000000)⟩],
    .empty⟩

theorem checked639 : row639.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25007/78125), (182961/156250), (1605137/1250000)⟩,
     ⟨(405343/2000000), (6163929/10000000), (745659/1000000)⟩],
    .empty⟩

theorem checked640 : row640.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1601389/5000000), (11542223/10000000), (401409/312500)⟩,
     ⟨(252393/1250000), (6066851/10000000), (3721671/5000000)⟩],
    .empty⟩

theorem checked641 : row641.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3203769/10000000), (11376343/10000000), (2568983/2000000)⟩,
     ⟨(50279/250000), (746311/1250000), (1485573/2000000)⟩],
    .empty⟩

theorem checked642 : row642.check Seed.band01.val.rho (Seed.band01.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1602389/5000000), (5628057/5000000), (3201229/2500000)⟩,
     ⟨(201231/1000000), (2950599/5000000), (3694681/5000000)⟩],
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

end Sharp.Step16.Projection

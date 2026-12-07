module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row14 : ProjectionRecord :=
  ⟨.defect,
    [⟨(437521/1000000), (12376053/10000000), (4205509/2500000)⟩],
    .empty⟩

theorem checked14 : row14.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row15 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1094017/2500000), (12370601/10000000), (3364027/2000000)⟩],
    .empty⟩

theorem checked15 : row15.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row16 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2188439/5000000), (772809/625000), (16818023/10000000)⟩],
    .empty⟩

theorem checked16 : row16.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row17 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4377641/10000000), (3089771/2500000), (168157/100000)⟩],
    .empty⟩

theorem checked17 : row17.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row18 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4378357/10000000), (494121/400000), (1050823/625000)⟩],
    .empty⟩

theorem checked18 : row18.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row19 : ProjectionRecord :=
  ⟨.defect,
    [⟨(273689/625000), (12342991/10000000), (8405213/5000000)⟩],
    .empty⟩

theorem checked19 : row19.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row20 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1094911/2500000), (6154423/5000000), (4201869/2500000)⟩],
    .empty⟩

theorem checked20 : row20.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row21 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1089777/2500000), (3060561/2500000), (16775019/10000000)⟩],
    .empty⟩

theorem checked21 : row21.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row22 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4358857/10000000), (12208131/10000000), (83841/50000)⟩],
    .empty⟩

theorem checked22 : row22.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row23 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4351643/10000000), (12174033/10000000), (8365077/5000000)⟩],
    .empty⟩

theorem checked23 : row23.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row24 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2172189/5000000), (758747/625000), (3338377/2000000)⟩],
    .empty⟩

theorem checked24 : row24.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row25 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4337061/10000000), (378309/312500), (16653393/10000000)⟩],
    .empty⟩

theorem checked25 : row25.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row26 : ProjectionRecord :=
  ⟨.defect,
    [⟨(865939/2000000), (75449/62500), (4153671/2500000)⟩],
    .empty⟩

theorem checked26 : row26.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row27 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4322279/10000000), (752451/625000), (207197/125000)⟩],
    .empty⟩

theorem checked27 : row27.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed001 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row14, checked14⟩
  | ⟨1, _⟩ => ⟨row15, checked15⟩
  | ⟨2, _⟩ => ⟨row16, checked16⟩
  | ⟨3, _⟩ => ⟨row17, checked17⟩
  | ⟨4, _⟩ => ⟨row18, checked18⟩
  | ⟨5, _⟩ => ⟨row19, checked19⟩
  | ⟨6, _⟩ => ⟨row20, checked20⟩
  | ⟨7, _⟩ => ⟨row21, checked21⟩
  | ⟨8, _⟩ => ⟨row22, checked22⟩
  | ⟨9, _⟩ => ⟨row23, checked23⟩
  | ⟨10, _⟩ => ⟨row24, checked24⟩
  | ⟨11, _⟩ => ⟨row25, checked25⟩
  | ⟨12, _⟩ => ⟨row26, checked26⟩
  | ⟨13, _⟩ => ⟨row27, checked27⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

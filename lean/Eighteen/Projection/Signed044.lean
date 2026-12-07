module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2931043/10000000), (2637409/2000000), (13087753/10000000)⟩],
    .empty⟩

theorem checked616 : row616.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2928929/10000000), (1638007/1250000), (6564189/5000000)⟩],
    .empty⟩

theorem checked617 : row617.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(146827/500000), (12942649/10000000), (1645569/1250000)⟩],
    .empty⟩

theorem checked618 : row618.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2943519/10000000), (12780937/10000000), (6598147/5000000)⟩],
    .empty⟩

theorem checked619 : row619.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1464193/5000000), (393217/312500), (13188331/10000000)⟩],
    .empty⟩

theorem checked620 : row620.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2934009/10000000), (12420637/10000000), (1321141/1000000)⟩],
    .empty⟩

theorem checked621 : row621.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(91841/312500), (3064531/2500000), (6615061/5000000)⟩],
    .empty⟩

theorem checked622 : row622.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2943069/10000000), (6047719/5000000), (6622247/5000000)⟩],
    .empty⟩

theorem checked623 : row623.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2946459/10000000), (5966307/5000000), (6627279/5000000)⟩],
    .empty⟩

theorem checked624 : row624.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(147453/500000), (1471211/1250000), (2652069/2000000)⟩],
    .empty⟩

theorem checked625 : row625.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2950853/10000000), (11606693/10000000), (13261889/10000000)⟩],
    .empty⟩

theorem checked626 : row626.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1475911/5000000), (5722677/5000000), (6629613/5000000)⟩],
    .empty⟩

theorem checked627 : row627.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(59039/200000), (5644809/5000000), (13252393/10000000)⟩],
    .empty⟩

theorem checked628 : row628.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row629 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1466913/5000000), (11133857/10000000), (13154307/10000000)⟩],
    .empty⟩

theorem checked629 : row629.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed044 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row616, checked616⟩
  | ⟨1, _⟩ => ⟨row617, checked617⟩
  | ⟨2, _⟩ => ⟨row618, checked618⟩
  | ⟨3, _⟩ => ⟨row619, checked619⟩
  | ⟨4, _⟩ => ⟨row620, checked620⟩
  | ⟨5, _⟩ => ⟨row621, checked621⟩
  | ⟨6, _⟩ => ⟨row622, checked622⟩
  | ⟨7, _⟩ => ⟨row623, checked623⟩
  | ⟨8, _⟩ => ⟨row624, checked624⟩
  | ⟨9, _⟩ => ⟨row625, checked625⟩
  | ⟨10, _⟩ => ⟨row626, checked626⟩
  | ⟨11, _⟩ => ⟨row627, checked627⟩
  | ⟨12, _⟩ => ⟨row628, checked628⟩
  | ⟨13, _⟩ => ⟨row629, checked629⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

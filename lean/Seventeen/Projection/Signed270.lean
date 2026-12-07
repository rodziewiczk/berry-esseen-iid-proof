module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3668417/5000000), (19010479/10000000), (10014141/5000000)⟩],
    .empty⟩

theorem checked3780 : row3780.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7509529/10000000), (1169623/625000), (4059309/2000000)⟩],
    .empty⟩

theorem checked3781 : row3781.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(152809/200000), (18197483/10000000), (5120889/2500000)⟩],
    .empty⟩

theorem checked3782 : row3782.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3893051/5000000), (17702497/10000000), (20644921/10000000)⟩],
    .empty⟩

theorem checked3783 : row3783.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3941969/5000000), (3434629/2000000), (828957/400000)⟩],
    .empty⟩

theorem checked3784 : row3784.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(199051/250000), (4159691/2500000), (20749657/10000000)⟩],
    .empty⟩

theorem checked3785 : row3785.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4010747/5000000), (16100559/10000000), (5182287/2500000)⟩],
    .empty⟩

theorem checked3786 : row3786.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4030817/5000000), (15559529/10000000), (20664299/10000000)⟩],
    .empty⟩

theorem checked3787 : row3787.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8052787/10000000), (14993297/10000000), (10266311/5000000)⟩],
    .empty⟩

theorem checked3788 : row3788.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254093/312500), (14592203/10000000), (1284433/625000)⟩],
    .empty⟩

theorem checked3789 : row3789.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4101417/5000000), (1784461/1250000), (10355759/5000000)⟩],
    .empty⟩

theorem checked3790 : row3790.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8253759/10000000), (6969963/5000000), (20827331/10000000)⟩],
    .empty⟩

theorem checked3791 : row3791.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8287403/10000000), (13590103/10000000), (5225387/2500000)⟩],
    .empty⟩

theorem checked3792 : row3792.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3793 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(409677/500000), (13223861/10000000), (10346877/5000000)⟩],
    .empty⟩

theorem checked3793 : row3793.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed270 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3780, checked3780⟩
  | ⟨1, _⟩ => ⟨row3781, checked3781⟩
  | ⟨2, _⟩ => ⟨row3782, checked3782⟩
  | ⟨3, _⟩ => ⟨row3783, checked3783⟩
  | ⟨4, _⟩ => ⟨row3784, checked3784⟩
  | ⟨5, _⟩ => ⟨row3785, checked3785⟩
  | ⟨6, _⟩ => ⟨row3786, checked3786⟩
  | ⟨7, _⟩ => ⟨row3787, checked3787⟩
  | ⟨8, _⟩ => ⟨row3788, checked3788⟩
  | ⟨9, _⟩ => ⟨row3789, checked3789⟩
  | ⟨10, _⟩ => ⟨row3790, checked3790⟩
  | ⟨11, _⟩ => ⟨row3791, checked3791⟩
  | ⟨12, _⟩ => ⟨row3792, checked3792⟩
  | ⟨13, _⟩ => ⟨row3793, checked3793⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

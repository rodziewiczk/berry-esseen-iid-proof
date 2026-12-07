module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14916813/10000000), (805301/400000), (6957249/2000000)⟩],
    .empty⟩

theorem checked4116 : row4116.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14895709/10000000), (9825103/5000000), (4302813/1250000)⟩],
    .empty⟩

theorem checked4117 : row4117.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7426103/5000000), (9582131/5000000), (17014779/5000000)⟩],
    .empty⟩

theorem checked4118 : row4118.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3697881/2500000), (18679689/10000000), (840311/250000)⟩],
    .empty⟩

theorem checked4119 : row4119.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3670627/2500000), (18168513/10000000), (16574947/5000000)⟩],
    .empty⟩

theorem checked4120 : row4120.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(729219/500000), (4421089/2500000), (8171359/2500000)⟩],
    .empty⟩

theorem checked4121 : row4121.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14439957/10000000), (4294177/2500000), (32179019/10000000)⟩],
    .empty⟩

theorem checked4122 : row4122.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14305127/10000000), (16710543/10000000), (31671171/10000000)⟩],
    .empty⟩

theorem checked4123 : row4123.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14129719/10000000), (16225137/10000000), (622539/200000)⟩],
    .empty⟩

theorem checked4124 : row4124.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13937667/10000000), (3935253/2500000), (15281951/5000000)⟩],
    .empty⟩

theorem checked4125 : row4125.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13731517/10000000), (15260171/10000000), (5996859/2000000)⟩],
    .empty⟩

theorem checked4126 : row4126.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13512129/10000000), (1847891/1250000), (29389137/10000000)⟩],
    .empty⟩

theorem checked4127 : row4127.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13209053/10000000), (14310393/10000000), (14320761/5000000)⟩],
    .empty⟩

theorem checked4128 : row4128.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2521159/2000000), (13822619/10000000), (27332741/10000000)⟩],
    .empty⟩

theorem checked4129 : row4129.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed294 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4116, checked4116⟩
  | ⟨1, _⟩ => ⟨row4117, checked4117⟩
  | ⟨2, _⟩ => ⟨row4118, checked4118⟩
  | ⟨3, _⟩ => ⟨row4119, checked4119⟩
  | ⟨4, _⟩ => ⟨row4120, checked4120⟩
  | ⟨5, _⟩ => ⟨row4121, checked4121⟩
  | ⟨6, _⟩ => ⟨row4122, checked4122⟩
  | ⟨7, _⟩ => ⟨row4123, checked4123⟩
  | ⟨8, _⟩ => ⟨row4124, checked4124⟩
  | ⟨9, _⟩ => ⟨row4125, checked4125⟩
  | ⟨10, _⟩ => ⟨row4126, checked4126⟩
  | ⟨11, _⟩ => ⟨row4127, checked4127⟩
  | ⟨12, _⟩ => ⟨row4128, checked4128⟩
  | ⟨13, _⟩ => ⟨row4129, checked4129⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

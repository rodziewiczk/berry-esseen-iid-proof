module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17183409/10000000), (4088537/2000000), (7008119/2000000)⟩],
    .empty⟩

theorem checked4116 : row4116.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3431309/2000000), (4988693/2500000), (17335901/5000000)⟩],
    .empty⟩

theorem checked4117 : row4117.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17103103/10000000), (1946229/1000000), (34273209/10000000)⟩],
    .empty⟩

theorem checked4118 : row4118.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8515819/5000000), (9486149/5000000), (16925757/5000000)⟩],
    .empty⟩

theorem checked4119 : row4119.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2112507/1250000), (9225863/5000000), (33381249/10000000)⟩],
    .empty⟩

theorem checked4120 : row4120.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8393189/5000000), (17962307/10000000), (32912659/10000000)⟩],
    .empty⟩

theorem checked4121 : row4121.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(830753/500000), (17444589/10000000), (32399077/10000000)⟩],
    .empty⟩

theorem checked4122 : row4122.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16458847/10000000), (339283/200000), (31886789/10000000)⟩],
    .empty⟩

theorem checked4123 : row4123.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16253843/10000000), (16471039/10000000), (15668283/5000000)⟩],
    .empty⟩

theorem checked4124 : row4124.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4007273/2500000), (319571/200000), (15383547/5000000)⟩],
    .empty⟩

theorem checked4125 : row4125.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7894283/5000000), (15489489/10000000), (6036261/2000000)⟩],
    .empty⟩

theorem checked4126 : row4126.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(621329/400000), (7502181/5000000), (2958019/1000000)⟩],
    .empty⟩

theorem checked4127 : row4127.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15183547/10000000), (14523669/10000000), (14413641/5000000)⟩],
    .empty⟩

theorem checked4128 : row4128.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7245271/5000000), (14024873/10000000), (42988/15625)⟩],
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

end Sharp.Step16.Projection

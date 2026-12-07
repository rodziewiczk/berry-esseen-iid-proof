module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(931793/1250000), (4965767/2500000), (18927673/10000000)⟩],
    .empty⟩

theorem checked4704 : row4704.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1863467/2500000), (3919067/2000000), (4842307/2500000)⟩],
    .empty⟩

theorem checked4705 : row4705.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1889219/2500000), (19105057/10000000), (4940757/2500000)⟩],
    .empty⟩

theorem checked4706 : row4706.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7758217/10000000), (18578097/10000000), (20063633/10000000)⟩],
    .empty⟩

theorem checked4707 : row4707.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3969731/5000000), (18037067/10000000), (20294259/10000000)⟩],
    .empty⟩

theorem checked4708 : row4708.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4051749/5000000), (17488749/10000000), (319721/156250)⟩],
    .empty⟩

theorem checked4709 : row4709.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1642677/2000000), (8455601/5000000), (5135271/2500000)⟩],
    .empty⟩

theorem checked4710 : row4710.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8400503/10000000), (8261423/5000000), (10400661/5000000)⟩],
    .empty⟩

theorem checked4711 : row4711.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8596309/10000000), (16236283/10000000), (21192489/10000000)⟩],
    .empty⟩

theorem checked4712 : row4712.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8769119/10000000), (3980081/2500000), (2152713/1000000)⟩],
    .empty⟩

theorem checked4713 : row4713.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1783423/2000000), (97353/62500), (681389/312500)⟩],
    .empty⟩

theorem checked4714 : row4714.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4503521/5000000), (15186479/10000000), (10999423/5000000)⟩],
    .empty⟩

theorem checked4715 : row4715.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4716 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9101409/10000000), (925307/625000), (22160117/10000000)⟩],
    .empty⟩

theorem checked4716 : row4716.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4717 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9062847/10000000), (14375463/10000000), (22080463/10000000)⟩],
    .empty⟩

theorem checked4717 : row4717.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed336 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4704, checked4704⟩
  | ⟨1, _⟩ => ⟨row4705, checked4705⟩
  | ⟨2, _⟩ => ⟨row4706, checked4706⟩
  | ⟨3, _⟩ => ⟨row4707, checked4707⟩
  | ⟨4, _⟩ => ⟨row4708, checked4708⟩
  | ⟨5, _⟩ => ⟨row4709, checked4709⟩
  | ⟨6, _⟩ => ⟨row4710, checked4710⟩
  | ⟨7, _⟩ => ⟨row4711, checked4711⟩
  | ⟨8, _⟩ => ⟨row4712, checked4712⟩
  | ⟨9, _⟩ => ⟨row4713, checked4713⟩
  | ⟨10, _⟩ => ⟨row4714, checked4714⟩
  | ⟨11, _⟩ => ⟨row4715, checked4715⟩
  | ⟨12, _⟩ => ⟨row4716, checked4716⟩
  | ⟨13, _⟩ => ⟨row4717, checked4717⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

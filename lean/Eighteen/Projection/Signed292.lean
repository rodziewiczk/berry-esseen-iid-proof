module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8424857/5000000), (19582503/10000000), (3815987/1000000)⟩],
    .empty⟩

theorem checked4088 : row4088.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2096513/1250000), (1198967/625000), (18857351/5000000)⟩],
    .empty⟩

theorem checked4089 : row4089.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(521199/312500), (18781147/10000000), (37252661/10000000)⟩],
    .empty⟩

theorem checked4090 : row4090.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4091 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8273189/5000000), (9178579/5000000), (9189711/2500000)⟩],
    .empty⟩

theorem checked4091 : row4091.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16426389/10000000), (2244559/1250000), (4533599/1250000)⟩],
    .empty⟩

theorem checked4092 : row4092.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8133857/5000000), (3507469/2000000), (4468451/1250000)⟩],
    .empty⟩

theorem checked4093 : row4093.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16125011/10000000), (17155017/10000000), (880839/250000)⟩],
    .empty⟩

theorem checked4094 : row4094.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7971743/5000000), (16750827/10000000), (34689013/10000000)⟩],
    .empty⟩

theorem checked4095 : row4095.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1575159/1000000), (2043613/1250000), (1365357/400000)⟩],
    .empty⟩

theorem checked4096 : row4096.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15575861/10000000), (15971363/10000000), (33586807/10000000)⟩],
    .empty⟩

theorem checked4097 : row4097.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3072857/2000000), (15574237/10000000), (33011987/10000000)⟩],
    .empty⟩

theorem checked4098 : row4098.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1514399/1000000), (3036037/2000000), (3242833/1000000)⟩],
    .empty⟩

theorem checked4099 : row4099.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14769851/10000000), (7395147/5000000), (15780121/5000000)⟩],
    .empty⟩

theorem checked4100 : row4100.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(222009/156250), (7201537/5000000), (30329389/10000000)⟩],
    .empty⟩

theorem checked4101 : row4101.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed292 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4088, checked4088⟩
  | ⟨1, _⟩ => ⟨row4089, checked4089⟩
  | ⟨2, _⟩ => ⟨row4090, checked4090⟩
  | ⟨3, _⟩ => ⟨row4091, checked4091⟩
  | ⟨4, _⟩ => ⟨row4092, checked4092⟩
  | ⟨5, _⟩ => ⟨row4093, checked4093⟩
  | ⟨6, _⟩ => ⟨row4094, checked4094⟩
  | ⟨7, _⟩ => ⟨row4095, checked4095⟩
  | ⟨8, _⟩ => ⟨row4096, checked4096⟩
  | ⟨9, _⟩ => ⟨row4097, checked4097⟩
  | ⟨10, _⟩ => ⟨row4098, checked4098⟩
  | ⟨11, _⟩ => ⟨row4099, checked4099⟩
  | ⟨12, _⟩ => ⟨row4100, checked4100⟩
  | ⟨13, _⟩ => ⟨row4101, checked4101⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

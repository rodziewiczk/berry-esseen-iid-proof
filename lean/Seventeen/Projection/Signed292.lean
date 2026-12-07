module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1125719/625000), (2464831/1250000), (38268653/10000000)⟩],
    .empty⟩

theorem checked4088 : row4088.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17928033/10000000), (9658563/5000000), (7564327/2000000)⟩],
    .empty⟩

theorem checked4089 : row4089.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8913469/5000000), (18911907/10000000), (7471493/2000000)⟩],
    .empty⟩

theorem checked4090 : row4090.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4091 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3536791/2000000), (577627/312500), (18430383/5000000)⟩],
    .empty⟩

theorem checked4091 : row4091.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17555077/10000000), (1808059/1000000), (36368749/10000000)⟩],
    .empty⟩

theorem checked4092 : row4092.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17383401/10000000), (17653773/10000000), (4480569/1250000)⟩],
    .empty⟩

theorem checked4093 : row4093.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861547/500000), (2158561/1250000), (35328981/10000000)⟩],
    .empty⟩

theorem checked4094 : row4094.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212939/125000), (674419/400000), (3478159/1000000)⟩],
    .empty⟩

theorem checked4095 : row4095.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4207093/2500000), (4113703/2500000), (8555939/2500000)⟩],
    .empty⟩

theorem checked4096 : row4096.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16640887/10000000), (4018783/2500000), (33675269/10000000)⟩],
    .empty⟩

theorem checked4097 : row4097.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8206667/5000000), (15674373/10000000), (16548921/5000000)⟩],
    .empty⟩

theorem checked4098 : row4098.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3235319/2000000), (7638381/5000000), (16255829/5000000)⟩],
    .empty⟩

theorem checked4099 : row4099.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98607/62500), (14883627/10000000), (15820847/5000000)⟩],
    .empty⟩

theorem checked4100 : row4100.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15178913/10000000), (7246483/5000000), (30409259/10000000)⟩],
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

end Sharp.Seventeen.Projection

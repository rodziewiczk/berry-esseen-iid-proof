module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(774417/400000), (4970223/2500000), (19205479/5000000)⟩],
    .empty⟩

theorem checked4088 : row4088.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9638791/5000000), (19475191/10000000), (4746777/1250000)⟩],
    .empty⟩

theorem checked4089 : row4089.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9587847/5000000), (9533367/5000000), (2345031/625000)⟩],
    .empty⟩

theorem checked4090 : row4090.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4091 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19027991/10000000), (18634607/10000000), (18516951/5000000)⟩],
    .empty⟩

theorem checked4091 : row4091.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9448641/5000000), (9114023/5000000), (2284591/625000)⟩],
    .empty⟩

theorem checked4092 : row4092.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18755913/10000000), (17825191/10000000), (36062489/10000000)⟩],
    .empty⟩

theorem checked4093 : row4093.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18564489/10000000), (139231/80000), (35537399/10000000)⟩],
    .empty⟩

theorem checked4094 : row4094.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2299607/1250000), (17018111/10000000), (8755853/2500000)⟩],
    .empty⟩

theorem checked4095 : row4095.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18181337/10000000), (415191/250000), (6895453/2000000)⟩],
    .empty⟩

theorem checked4096 : row4096.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17954989/10000000), (16199909/10000000), (1356867/400000)⟩],
    .empty⟩

theorem checked4097 : row4097.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17718371/10000000), (15795171/10000000), (33357159/10000000)⟩],
    .empty⟩

theorem checked4098 : row4098.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8736029/5000000), (15393677/10000000), (32784217/10000000)⟩],
    .empty⟩

theorem checked4099 : row4099.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3412981/2000000), (14997067/10000000), (31950307/10000000)⟩],
    .empty⟩

theorem checked4100 : row4100.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16435671/10000000), (2920537/2000000), (1921383/625000)⟩],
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

end Sharp.Step16.Projection

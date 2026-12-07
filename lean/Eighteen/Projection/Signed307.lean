module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4059173/5000000), (1257651/625000), (15968663/10000000)⟩],
    .empty⟩

theorem checked4298 : row4298.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(164107/200000), (10041733/5000000), (16439287/10000000)⟩],
    .empty⟩

theorem checked4299 : row4299.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1629741/2000000), (4918687/2500000), (1686157/1000000)⟩],
    .empty⟩

theorem checked4300 : row4300.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(810801/1000000), (19283411/10000000), (17253619/10000000)⟩],
    .empty⟩

theorem checked4301 : row4301.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8108021/10000000), (4776613/2500000), (14247/8000)⟩],
    .empty⟩

theorem checked4302 : row4302.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2032573/2500000), (18993417/10000000), (920627/500000)⟩],
    .empty⟩

theorem checked4303 : row4303.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1014739/1250000), (18832431/10000000), (3791393/2000000)⟩],
    .empty⟩

theorem checked4304 : row4304.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8334803/10000000), (9321639/5000000), (9729981/5000000)⟩],
    .empty⟩

theorem checked4305 : row4305.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2130523/2500000), (9202437/5000000), (1989897/1000000)⟩],
    .empty⟩

theorem checked4306 : row4306.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8727167/10000000), (567723/312500), (2540051/1250000)⟩,
     ⟨(5792609/10000000), (2503463/2500000), (6182191/5000000)⟩],
    .empty⟩

theorem checked4307 : row4307.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8915787/10000000), (17903433/10000000), (20696271/10000000)⟩,
     ⟨(1455953/2500000), (9780429/10000000), (12323189/10000000)⟩],
    .empty⟩

theorem checked4308 : row4308.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1812107/2000000), (17592533/10000000), (10502603/5000000)⟩,
     ⟨(584061/1000000), (9535677/10000000), (6120523/5000000)⟩],
    .empty⟩

theorem checked4309 : row4309.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1148489/1250000), (17259387/10000000), (1329323/625000)⟩,
     ⟨(5844557/10000000), (9283503/10000000), (12122827/10000000)⟩],
    .empty⟩

theorem checked4310 : row4310.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9280207/10000000), (3381033/2000000), (21449103/10000000)⟩,
     ⟨(1448003/2500000), (225559/250000), (11829781/10000000)⟩],
    .empty⟩

theorem checked4311 : row4311.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed307 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4298, checked4298⟩
  | ⟨1, _⟩ => ⟨row4299, checked4299⟩
  | ⟨2, _⟩ => ⟨row4300, checked4300⟩
  | ⟨3, _⟩ => ⟨row4301, checked4301⟩
  | ⟨4, _⟩ => ⟨row4302, checked4302⟩
  | ⟨5, _⟩ => ⟨row4303, checked4303⟩
  | ⟨6, _⟩ => ⟨row4304, checked4304⟩
  | ⟨7, _⟩ => ⟨row4305, checked4305⟩
  | ⟨8, _⟩ => ⟨row4306, checked4306⟩
  | ⟨9, _⟩ => ⟨row4307, checked4307⟩
  | ⟨10, _⟩ => ⟨row4308, checked4308⟩
  | ⟨11, _⟩ => ⟨row4309, checked4309⟩
  | ⟨12, _⟩ => ⟨row4310, checked4310⟩
  | ⟨13, _⟩ => ⟨row4311, checked4311⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

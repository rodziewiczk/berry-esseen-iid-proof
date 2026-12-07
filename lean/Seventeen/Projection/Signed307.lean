module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4369117/5000000), (1011729/500000), (16090189/10000000)⟩],
    .empty⟩

theorem checked4298 : row4298.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1766927/2000000), (5049293/2500000), (8280807/5000000)⟩],
    .empty⟩

theorem checked4299 : row4299.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4389113/5000000), (9895289/5000000), (1698429/1000000)⟩],
    .empty⟩

theorem checked4300 : row4300.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4369659/5000000), (19401737/10000000), (8688539/5000000)⟩],
    .empty⟩

theorem checked4301 : row4301.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8742027/10000000), (3845339/2000000), (717293/400000)⟩],
    .empty⟩

theorem checked4302 : row4302.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350787/400000), (4779201/2500000), (2317181/1250000)⟩],
    .empty⟩

theorem checked4303 : row4303.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4379613/5000000), (4739527/2500000), (19082311/10000000)⟩],
    .empty⟩

theorem checked4304 : row4304.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4493893/5000000), (9385439/5000000), (19585383/10000000)⟩],
    .empty⟩

theorem checked4305 : row4305.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9186457/10000000), (3706617/2000000), (5005801/2500000)⟩,
     ⟨(3046661/5000000), (5174717/5000000), (12305107/10000000)⟩],
    .empty⟩

theorem checked4306 : row4306.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9406467/10000000), (18297769/10000000), (10222631/5000000)⟩,
     ⟨(6234617/10000000), (10127417/10000000), (12568909/10000000)⟩],
    .empty⟩

theorem checked4307 : row4307.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9608461/10000000), (18036081/10000000), (20821397/10000000)⟩,
     ⟨(1254811/2000000), (9894817/10000000), (3135663/2500000)⟩],
    .empty⟩

theorem checked4308 : row4308.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4880981/5000000), (221573/125000), (33807/16000)⟩,
     ⟨(6298003/10000000), (4825103/5000000), (12475339/10000000)⟩],
    .empty⟩

theorem checked4309 : row4309.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(154641/156250), (2174169/1250000), (2674059/1250000)⟩,
     ⟨(6308511/10000000), (4698947/5000000), (12373211/10000000)⟩],
    .empty⟩

theorem checked4310 : row4310.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4311 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(79959/80000), (8519889/5000000), (10785871/5000000)⟩,
     ⟨(622499/1000000), (4568081/5000000), (2400331/2000000)⟩],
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

end Sharp.Seventeen.Projection

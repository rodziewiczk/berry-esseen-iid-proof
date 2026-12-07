module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7284811/10000000), (3848383/2000000), (9671397/5000000)⟩],
    .empty⟩

theorem checked4242 : row4242.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7467797/10000000), (19048033/10000000), (2462233/1250000)⟩],
    .empty⟩

theorem checked4243 : row4243.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(957393/1250000), (18541857/10000000), (62461/31250)⟩],
    .empty⟩

theorem checked4244 : row4244.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7835547/10000000), (9012837/5000000), (10107937/5000000)⟩],
    .empty⟩

theorem checked4245 : row4245.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7963711/10000000), (8736209/5000000), (10179269/5000000)⟩],
    .empty⟩

theorem checked4246 : row4246.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2026467/2500000), (2117839/1250000), (5118283/2500000)⟩],
    .empty⟩

theorem checked4247 : row4247.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8193167/10000000), (1637577/1000000), (10252379/5000000)⟩],
    .empty⟩

theorem checked4248 : row4248.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8258331/10000000), (7905791/5000000), (10242427/5000000)⟩],
    .empty⟩

theorem checked4249 : row4249.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4183899/5000000), (961941/625000), (20616831/10000000)⟩],
    .empty⟩

theorem checked4250 : row4250.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8519583/10000000), (3018007/2000000), (326601/156250)⟩],
    .empty⟩

theorem checked4251 : row4251.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8618811/10000000), (3686431/2500000), (4222749/2000000)⟩],
    .empty⟩

theorem checked4252 : row4252.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8725547/10000000), (14410953/10000000), (21298903/10000000)⟩],
    .empty⟩

theorem checked4253 : row4253.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4254 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8778071/10000000), (14028677/10000000), (21409431/10000000)⟩],
    .empty⟩

theorem checked4254 : row4254.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4255 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1720169/2000000), (13625911/10000000), (4207229/2000000)⟩],
    .empty⟩

theorem checked4255 : row4255.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed303 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4242, checked4242⟩
  | ⟨1, _⟩ => ⟨row4243, checked4243⟩
  | ⟨2, _⟩ => ⟨row4244, checked4244⟩
  | ⟨3, _⟩ => ⟨row4245, checked4245⟩
  | ⟨4, _⟩ => ⟨row4246, checked4246⟩
  | ⟨5, _⟩ => ⟨row4247, checked4247⟩
  | ⟨6, _⟩ => ⟨row4248, checked4248⟩
  | ⟨7, _⟩ => ⟨row4249, checked4249⟩
  | ⟨8, _⟩ => ⟨row4250, checked4250⟩
  | ⟨9, _⟩ => ⟨row4251, checked4251⟩
  | ⟨10, _⟩ => ⟨row4252, checked4252⟩
  | ⟨11, _⟩ => ⟨row4253, checked4253⟩
  | ⟨12, _⟩ => ⟨row4254, checked4254⟩
  | ⟨13, _⟩ => ⟨row4255, checked4255⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

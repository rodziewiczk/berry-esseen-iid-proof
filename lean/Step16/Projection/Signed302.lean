module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4382159/5000000), (4906481/2500000), (2633967/1250000)⟩],
    .empty⟩

theorem checked4228 : row4228.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2246919/2500000), (19493109/10000000), (21372561/10000000)⟩],
    .empty⟩

theorem checked4229 : row4229.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9160279/10000000), (9472037/5000000), (21582381/10000000)⟩],
    .empty⟩

theorem checked4230 : row4230.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9348763/10000000), (18415923/10000000), (21759569/10000000)⟩],
    .empty⟩

theorem checked4231 : row4231.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(948113/1000000), (8925333/5000000), (4370223/2000000)⟩],
    .empty⟩

theorem checked4232 : row4232.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(96293/100000), (3462413/2000000), (4383321/2000000)⟩],
    .empty⟩

theorem checked4233 : row4233.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(485711/500000), (52299/31250), (21899197/10000000)⟩],
    .empty⟩

theorem checked4234 : row4234.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4867467/5000000), (16122771/10000000), (21802563/10000000)⟩],
    .empty⟩

theorem checked4235 : row4235.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1953753/2000000), (15547/10000), (2168689/1000000)⟩],
    .empty⟩

theorem checked4236 : row4236.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4941069/5000000), (472981/312500), (5436031/2500000)⟩],
    .empty⟩

theorem checked4237 : row4237.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4988103/5000000), (3698729/2500000), (2192719/1000000)⟩],
    .empty⟩

theorem checked4238 : row4238.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5022669/5000000), (14434159/10000000), (2757641/1250000)⟩,
     ⟨(2783331/5000000), (998291/1250000), (12088647/10000000)⟩],
    .empty⟩

theorem checked4239 : row4239.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4240 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10085459/10000000), (7025931/5000000), (1383953/625000)⟩],
    .empty⟩

theorem checked4240 : row4240.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4241 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1238203/1250000), (13655331/10000000), (21796807/10000000)⟩],
    .empty⟩

theorem checked4241 : row4241.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed302 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4228, checked4228⟩
  | ⟨1, _⟩ => ⟨row4229, checked4229⟩
  | ⟨2, _⟩ => ⟨row4230, checked4230⟩
  | ⟨3, _⟩ => ⟨row4231, checked4231⟩
  | ⟨4, _⟩ => ⟨row4232, checked4232⟩
  | ⟨5, _⟩ => ⟨row4233, checked4233⟩
  | ⟨6, _⟩ => ⟨row4234, checked4234⟩
  | ⟨7, _⟩ => ⟨row4235, checked4235⟩
  | ⟨8, _⟩ => ⟨row4236, checked4236⟩
  | ⟨9, _⟩ => ⟨row4237, checked4237⟩
  | ⟨10, _⟩ => ⟨row4238, checked4238⟩
  | ⟨11, _⟩ => ⟨row4239, checked4239⟩
  | ⟨12, _⟩ => ⟨row4240, checked4240⟩
  | ⟨13, _⟩ => ⟨row4241, checked4241⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

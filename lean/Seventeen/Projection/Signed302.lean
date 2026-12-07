module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1008671/1250000), (9729721/5000000), (20910201/10000000)⟩],
    .empty⟩

theorem checked4228 : row4228.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(827713/1000000), (19326923/10000000), (10606453/5000000)⟩],
    .empty⟩

theorem checked4229 : row4229.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(337573/400000), (3755703/2000000), (1071301/500000)⟩],
    .empty⟩

theorem checked4230 : row4230.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8614239/10000000), (72997/40000), (21604667/10000000)⟩],
    .empty⟩

theorem checked4231 : row4231.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8738589/10000000), (17684493/10000000), (2712381/1250000)⟩],
    .empty⟩

theorem checked4232 : row4232.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4437463/5000000), (17144121/10000000), (21765087/10000000)⟩],
    .empty⟩

theorem checked4233 : row4233.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8954691/10000000), (2071019/1250000), (5437523/2500000)⟩],
    .empty⟩

theorem checked4234 : row4234.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8976989/10000000), (15957837/10000000), (21657663/10000000)⟩],
    .empty⟩

theorem checked4235 : row4235.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(900877/1000000), (7691223/5000000), (21543961/10000000)⟩],
    .empty⟩

theorem checked4236 : row4236.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4557483/5000000), (1872061/1250000), (5400661/2500000)⟩],
    .empty⟩

theorem checked4237 : row4237.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(230133/250000), (14636929/10000000), (5446987/2500000)⟩],
    .empty⟩

theorem checked4238 : row4238.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2318061/2500000), (14277133/10000000), (5480991/2500000)⟩],
    .empty⟩

theorem checked4239 : row4239.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4240 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9312523/10000000), (13896381/10000000), (22008461/10000000)⟩],
    .empty⟩

theorem checked4240 : row4240.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4241 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9145531/10000000), (6750481/5000000), (541563/250000)⟩],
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

end Sharp.Seventeen.Projection

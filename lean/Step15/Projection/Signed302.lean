module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9592943/10000000), (9911721/5000000), (2126351/1000000)⟩],
    .empty⟩

theorem checked4228 : row4228.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1229307/1250000), (4922551/2500000), (21562073/10000000)⟩],
    .empty⟩

theorem checked4229 : row4229.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10018901/10000000), (9570197/5000000), (21768023/10000000)⟩],
    .empty⟩

theorem checked4230 : row4230.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10223243/10000000), (1163341/625000), (21943443/10000000)⟩],
    .empty⟩

theorem checked4231 : row4231.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10364737/10000000), (9023787/5000000), (2753957/1250000)⟩],
    .empty⟩

theorem checked4232 : row4232.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5263481/5000000), (17510971/10000000), (5524117/2500000)⟩],
    .empty⟩

theorem checked4233 : row4233.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10617753/10000000), (846703/500000), (22076223/10000000)⟩],
    .empty⟩

theorem checked4234 : row4234.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(425443/400000), (8159061/5000000), (21974679/10000000)⟩],
    .empty⟩

theorem checked4235 : row4235.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2668059/2500000), (15741873/10000000), (1366043/625000)⟩],
    .empty⟩

theorem checked4236 : row4236.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10793829/10000000), (7662801/5000000), (21912209/10000000)⟩],
    .empty⟩

theorem checked4237 : row4237.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2178347/2000000), (299643/200000), (22092693/10000000)⟩,
     ⟨(1518423/2500000), (2100223/2500000), (97332/78125)⟩],
    .empty⟩

theorem checked4238 : row4238.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2192599/2000000), (3655077/2500000), (22224233/10000000)⟩,
     ⟨(1217057/2000000), (4062337/5000000), (1235409/1000000)⟩],
    .empty⟩

theorem checked4239 : row4239.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11002383/10000000), (7118113/5000000), (22303583/10000000)⟩,
     ⟨(6081727/10000000), (7844497/10000000), (3052877/2500000)⟩],
    .empty⟩

theorem checked4240 : row4240.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4241 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2701887/2500000), (345961/250000), (21956589/10000000)⟩],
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

end Sharp.Step15.Projection

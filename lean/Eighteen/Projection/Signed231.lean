module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11170963/10000000), (18721989/10000000), (5886233/2000000)⟩],
    .empty⟩

theorem checked3234 : row3234.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28011/25000), (9165079/5000000), (29259153/10000000)⟩],
    .empty⟩

theorem checked3235 : row3235.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5599557/5000000), (17898181/10000000), (29039607/10000000)⟩],
    .empty⟩

theorem checked3236 : row3236.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5590173/5000000), (8732757/5000000), (5759043/2000000)⟩],
    .empty⟩

theorem checked3237 : row3237.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(557349/500000), (3406267/2000000), (14263031/5000000)⟩],
    .empty⟩

theorem checked3238 : row3238.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2775421/2500000), (259353/156250), (14117641/5000000)⟩],
    .empty⟩

theorem checked3239 : row3239.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2208469/2000000), (16165331/10000000), (27921963/10000000)⟩],
    .empty⟩

theorem checked3240 : row3240.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2742871/2500000), (1574207/1000000), (27588933/10000000)⟩],
    .empty⟩

theorem checked3241 : row3241.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1088833/1000000), (3831961/2500000), (27236239/10000000)⟩],
    .empty⟩

theorem checked3242 : row3242.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2698067/2500000), (1864247/1250000), (26864001/10000000)⟩],
    .empty⟩

theorem checked3243 : row3243.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10658601/10000000), (7238363/5000000), (26452761/10000000)⟩],
    .empty⟩

theorem checked3244 : row3244.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2635759/2500000), (3517419/2500000), (26048189/10000000)⟩],
    .empty⟩

theorem checked3245 : row3245.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10379023/10000000), (13630057/10000000), (1599683/625000)⟩],
    .empty⟩

theorem checked3246 : row3246.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4985569/5000000), (6597617/5000000), (6147987/2500000)⟩],
    .empty⟩

theorem checked3247 : row3247.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed231 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3234, checked3234⟩
  | ⟨1, _⟩ => ⟨row3235, checked3235⟩
  | ⟨2, _⟩ => ⟨row3236, checked3236⟩
  | ⟨3, _⟩ => ⟨row3237, checked3237⟩
  | ⟨4, _⟩ => ⟨row3238, checked3238⟩
  | ⟨5, _⟩ => ⟨row3239, checked3239⟩
  | ⟨6, _⟩ => ⟨row3240, checked3240⟩
  | ⟨7, _⟩ => ⟨row3241, checked3241⟩
  | ⟨8, _⟩ => ⟨row3242, checked3242⟩
  | ⟨9, _⟩ => ⟨row3243, checked3243⟩
  | ⟨10, _⟩ => ⟨row3244, checked3244⟩
  | ⟨11, _⟩ => ⟨row3245, checked3245⟩
  | ⟨12, _⟩ => ⟨row3246, checked3246⟩
  | ⟨13, _⟩ => ⟨row3247, checked3247⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

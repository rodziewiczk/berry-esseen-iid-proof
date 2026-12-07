module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row70 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3374893/10000000), (2460757/2000000), (117763/80000)⟩],
    .empty⟩

theorem checked70 : row70.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row71 : ProjectionRecord :=
  ⟨.defect,
    [⟨(844187/2500000), (1229389/1000000), (14724537/10000000)⟩],
    .empty⟩

theorem checked71 : row71.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row72 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3378481/10000000), (12269211/10000000), (14727999/10000000)⟩],
    .empty⟩

theorem checked72 : row72.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row73 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3380091/10000000), (3051427/2500000), (2946153/2000000)⟩],
    .empty⟩

theorem checked73 : row73.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row74 : ProjectionRecord :=
  ⟨.defect,
    [⟨(422697/1250000), (12142231/10000000), (14732837/10000000)⟩],
    .empty⟩

theorem checked74 : row74.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row75 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1691467/5000000), (6039391/5000000), (14734217/10000000)⟩],
    .empty⟩

theorem checked75 : row75.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row76 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1692083/5000000), (6007681/5000000), (14734907/10000000)⟩],
    .empty⟩

theorem checked76 : row76.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row77 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3385269/10000000), (11951973/10000000), (1473491/1000000)⟩],
    .empty⟩

theorem checked77 : row77.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row78 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3386243/10000000), (5944309/5000000), (14734229/10000000)⟩],
    .empty⟩

theorem checked78 : row78.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row79 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1693543/5000000), (11825299/10000000), (14732867/10000000)⟩],
    .empty⟩

theorem checked79 : row79.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row80 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1693899/5000000), (11762017/10000000), (589233/400000)⟩],
    .empty⟩

theorem checked80 : row80.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row81 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1694189/5000000), (5849387/5000000), (14728107/10000000)⟩],
    .empty⟩

theorem checked81 : row81.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row82 : ProjectionRecord :=
  ⟨.defect,
    [⟨(338011/1000000), (11635573/10000000), (2935933/2000000)⟩],
    .empty⟩

theorem checked82 : row82.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row83 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3368447/10000000), (2315021/2000000), (14613673/10000000)⟩],
    .empty⟩

theorem checked83 : row83.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed005 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row70, checked70⟩
  | ⟨1, _⟩ => ⟨row71, checked71⟩
  | ⟨2, _⟩ => ⟨row72, checked72⟩
  | ⟨3, _⟩ => ⟨row73, checked73⟩
  | ⟨4, _⟩ => ⟨row74, checked74⟩
  | ⟨5, _⟩ => ⟨row75, checked75⟩
  | ⟨6, _⟩ => ⟨row76, checked76⟩
  | ⟨7, _⟩ => ⟨row77, checked77⟩
  | ⟨8, _⟩ => ⟨row78, checked78⟩
  | ⟨9, _⟩ => ⟨row79, checked79⟩
  | ⟨10, _⟩ => ⟨row80, checked80⟩
  | ⟨11, _⟩ => ⟨row81, checked81⟩
  | ⟨12, _⟩ => ⟨row82, checked82⟩
  | ⟨13, _⟩ => ⟨row83, checked83⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

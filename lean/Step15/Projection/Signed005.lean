module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row70 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4279801/10000000), (1577927/1250000), (7512623/5000000)⟩,
     ⟨(309191/1000000), (1860197/2500000), (2266209/2500000)⟩],
    .empty⟩

theorem checked70 : row70.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row71 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4282353/10000000), (12613941/10000000), (15030321/10000000)⟩,
     ⟨(1548501/5000000), (1860181/2500000), (364289/400000)⟩],
    .empty⟩

theorem checked71 : row71.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row72 : ProjectionRecord :=
  ⟨.defect,
    [⟨(133899/312500), (6293669/5000000), (15034731/10000000)⟩,
     ⟨(387773/1250000), (7431469/10000000), (457457/500000)⟩],
    .empty⟩

theorem checked72 : row72.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row73 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2143521/5000000), (6261889/5000000), (3759619/2500000)⟩,
     ⟨(3106779/10000000), (7402391/10000000), (4593307/5000000)⟩],
    .empty⟩

theorem checked73 : row73.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row74 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171567/400000), (3115061/2500000), (15041559/10000000)⟩,
     ⟨(3107741/10000000), (7373219/10000000), (4601021/5000000)⟩],
    .empty⟩

theorem checked74 : row74.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row75 : ProjectionRecord :=
  ⟨.defect,
    [⟨(858233/2000000), (12396737/10000000), (7521991/5000000)⟩,
     ⟨(1554347/5000000), (1468791/2000000), (4608611/5000000)⟩],
    .empty⟩

theorem checked75 : row75.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row76 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4293011/10000000), (6166629/5000000), (3761437/2500000)⟩,
     ⟨(1554819/5000000), (7314601/10000000), (1154019/1250000)⟩],
    .empty⟩

theorem checked76 : row76.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row77 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4294711/10000000), (12269811/10000000), (15046859/10000000)⟩,
     ⟨(311057/1000000), (3642579/5000000), (9246831/10000000)⟩],
    .empty⟩

theorem checked77 : row77.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row78 : ProjectionRecord :=
  ⟨.defect,
    [⟨(537033/1250000), (12206397/10000000), (7523659/5000000)⟩,
     ⟨(777859/2500000), (7253781/10000000), (9260963/10000000)⟩],
    .empty⟩

theorem checked78 : row78.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row79 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1074417/2500000), (6071509/5000000), (7523563/5000000)⟩,
     ⟨(19433/62500), (225541/312500), (9257941/10000000)⟩],
    .empty⟩

theorem checked79 : row79.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row80 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4298923/10000000), (483187/400000), (15046287/10000000)⟩,
     ⟨(194191/625000), (1436163/2000000), (4627293/5000000)⟩],
    .empty⟩

theorem checked80 : row80.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row81 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2150013/5000000), (3004093/2500000), (7522401/5000000)⟩,
     ⟨(3104761/10000000), (714429/1000000), (4625447/5000000)⟩],
    .empty⟩

theorem checked81 : row81.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row82 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2145211/5000000), (11953109/10000000), (599919/400000)⟩,
     ⟨(154649/500000), (1775877/2500000), (9204609/10000000)⟩],
    .empty⟩

theorem checked82 : row82.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row83 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1069173/2500000), (11889889/10000000), (3733419/2500000)⟩,
     ⟨(3078997/10000000), (3531171/5000000), (9145329/10000000)⟩],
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

end Sharp.Step15.Projection

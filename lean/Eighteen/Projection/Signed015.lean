module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2092453/10000000), (5885721/5000000), (4835893/5000000)⟩],
    .empty⟩

theorem checked210 : row210.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1045787/5000000), (11765753/10000000), (9700107/10000000)⟩,
     ⟨(227173/2000000), (5753323/10000000), (2780239/5000000)⟩],
    .empty⟩

theorem checked211 : row211.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2078191/10000000), (11687337/10000000), (4863603/5000000)⟩,
     ⟨(8823/78125), (5717217/10000000), (43781/78125)⟩],
    .empty⟩

theorem checked212 : row212.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2061753/10000000), (11590947/10000000), (4876539/5000000)⟩,
     ⟨(224391/2000000), (5671157/10000000), (3529/6250)⟩],
    .empty⟩

theorem checked213 : row213.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2045329/10000000), (11494431/10000000), (4888861/5000000)⟩,
     ⟨(559897/5000000), (351557/625000), (5688327/10000000)⟩],
    .empty⟩

theorem checked214 : row214.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(507231/2500000), (2279559/2000000), (9801133/10000000)⟩,
     ⟨(223813/2000000), (5578487/10000000), (5716791/10000000)⟩],
    .empty⟩

theorem checked215 : row215.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1006271/5000000), (2825261/2500000), (9823311/10000000)⟩,
     ⟨(279399/2500000), (5521797/10000000), (5736033/10000000)⟩],
    .empty⟩

theorem checked216 : row216.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(249523/1250000), (5602093/5000000), (9844253/10000000)⟩,
     ⟨(1116149/10000000), (1365741/2500000), (2877451/5000000)⟩],
    .empty⟩

theorem checked217 : row217.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(495057/2500000), (11108847/10000000), (4932141/5000000)⟩,
     ⟨(1114887/10000000), (270259/500000), (2886899/5000000)⟩],
    .empty⟩

theorem checked218 : row218.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(987411/5000000), (11046999/10000000), (9913999/10000000)⟩,
     ⟨(112241/1000000), (1342407/2500000), (1450979/2500000)⟩],
    .empty⟩

theorem checked219 : row219.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1970037/10000000), (2749271/2500000), (9973597/10000000)⟩,
     ⟨(1128961/10000000), (5334283/10000000), (2911981/5000000)⟩],
    .empty⟩

theorem checked220 : row220.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(61413/312500), (5473291/5000000), (5016037/5000000)⟩,
     ⟨(1135447/10000000), (2649447/5000000), (5843313/10000000)⟩],
    .empty⟩

theorem checked221 : row221.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1960363/10000000), (5447751/5000000), (314833/312500)⟩,
     ⟨(570467/5000000), (5263711/10000000), (731623/1250000)⟩],
    .empty⟩

theorem checked222 : row222.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(484929/2500000), (86499/80000), (5011037/5000000)⟩,
     ⟨(570119/5000000), (1045429/2000000), (5801161/10000000)⟩],
    .empty⟩

theorem checked223 : row223.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed015 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row210, checked210⟩
  | ⟨1, _⟩ => ⟨row211, checked211⟩
  | ⟨2, _⟩ => ⟨row212, checked212⟩
  | ⟨3, _⟩ => ⟨row213, checked213⟩
  | ⟨4, _⟩ => ⟨row214, checked214⟩
  | ⟨5, _⟩ => ⟨row215, checked215⟩
  | ⟨6, _⟩ => ⟨row216, checked216⟩
  | ⟨7, _⟩ => ⟨row217, checked217⟩
  | ⟨8, _⟩ => ⟨row218, checked218⟩
  | ⟨9, _⟩ => ⟨row219, checked219⟩
  | ⟨10, _⟩ => ⟨row220, checked220⟩
  | ⟨11, _⟩ => ⟨row221, checked221⟩
  | ⟨12, _⟩ => ⟨row222, checked222⟩
  | ⟨13, _⟩ => ⟨row223, checked223⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

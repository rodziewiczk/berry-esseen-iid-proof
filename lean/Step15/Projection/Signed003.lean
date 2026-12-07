module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row42 : ProjectionRecord :=
  ⟨.defect,
    [⟨(293901/625000), (12636147/10000000), (801587/500000)⟩,
     ⟨(3446587/10000000), (382829/500000), (152167/156250)⟩],
    .empty⟩

theorem checked42 : row42.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row43 : ProjectionRecord :=
  ⟨.defect,
    [⟨(470413/1000000), (12627717/10000000), (8016043/5000000)⟩,
     ⟨(215741/625000), (239249/312500), (1221869/1250000)⟩],
    .empty⟩

theorem checked43 : row43.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row44 : ProjectionRecord :=
  ⟨.defect,
    [⟨(294109/625000), (2523781/2000000), (3206401/2000000)⟩,
     ⟨(3457071/10000000), (765499/1000000), (9810747/10000000)⟩],
    .empty⟩

theorem checked44 : row44.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row45 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4707257/10000000), (12592789/10000000), (16031497/10000000)⟩,
     ⟨(1729557/5000000), (764467/1000000), (9828813/10000000)⟩],
    .empty⟩

theorem checked45 : row45.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row46 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4708669/10000000), (6271189/5000000), (3206113/2000000)⟩,
     ⟨(3460147/10000000), (3810609/5000000), (4920629/5000000)⟩],
    .empty⟩

theorem checked46 : row46.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row47 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4709979/10000000), (12491997/10000000), (2003651/1250000)⟩,
     ⟨(216323/625000), (7597713/10000000), (4926763/5000000)⟩],
    .empty⟩

theorem checked47 : row47.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row48 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2355593/5000000), (6220823/5000000), (1602743/1000000)⟩,
     ⟨(1731089/5000000), (1514831/2000000), (1973123/2000000)⟩],
    .empty⟩

theorem checked48 : row48.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row49 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4712291/10000000), (12391327/10000000), (16025231/10000000)⟩,
     ⟨(138527/400000), (1510109/2000000), (395101/400000)⟩],
    .empty⟩

theorem checked49 : row49.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row50 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1178323/2500000), (154263/125000), (4005653/2500000)⟩,
     ⟨(21651/62500), (1881721/2500000), (1236157/1250000)⟩],
    .empty⟩

theorem checked50 : row50.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row51 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4714189/10000000), (12290787/10000000), (2002447/1250000)⟩,
     ⟨(3463351/10000000), (3751587/5000000), (9890847/10000000)⟩],
    .empty⟩

theorem checked51 : row51.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row52 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4714981/10000000), (12240567/10000000), (16016123/10000000)⟩,
     ⟨(1730777/5000000), (7478591/10000000), (4943459/5000000)⟩],
    .empty⟩

theorem checked52 : row52.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row53 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235403/500000), (12190383/10000000), (15981349/10000000)⟩,
     ⟨(3454167/10000000), (1489323/2000000), (1232373/1250000)⟩],
    .empty⟩

theorem checked53 : row53.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row54 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1174083/2500000), (2428047/2000000), (15927057/10000000)⟩,
     ⟨(3442421/10000000), (463347/625000), (1226101/1250000)⟩],
    .empty⟩

theorem checked54 : row54.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row55 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2327997/5000000), (75321/62500), (15836949/10000000)⟩,
     ⟨(857317/2500000), (3688479/5000000), (9754831/10000000)⟩],
    .empty⟩

theorem checked55 : row55.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed003 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row42, checked42⟩
  | ⟨1, _⟩ => ⟨row43, checked43⟩
  | ⟨2, _⟩ => ⟨row44, checked44⟩
  | ⟨3, _⟩ => ⟨row45, checked45⟩
  | ⟨4, _⟩ => ⟨row46, checked46⟩
  | ⟨5, _⟩ => ⟨row47, checked47⟩
  | ⟨6, _⟩ => ⟨row48, checked48⟩
  | ⟨7, _⟩ => ⟨row49, checked49⟩
  | ⟨8, _⟩ => ⟨row50, checked50⟩
  | ⟨9, _⟩ => ⟨row51, checked51⟩
  | ⟨10, _⟩ => ⟨row52, checked52⟩
  | ⟨11, _⟩ => ⟨row53, checked53⟩
  | ⟨12, _⟩ => ⟨row54, checked54⟩
  | ⟨13, _⟩ => ⟨row55, checked55⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

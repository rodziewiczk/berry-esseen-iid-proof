module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row84 : ProjectionRecord :=
  ⟨.defect,
    [⟨(937993/2500000), (2502193/2000000), (14430011/10000000)⟩],
    .empty⟩

theorem checked84 : row84.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row85 : ProjectionRecord :=
  ⟨.defect,
    [⟨(938621/2500000), (62503/50000), (14436989/10000000)⟩],
    .empty⟩

theorem checked85 : row85.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row86 : ProjectionRecord :=
  ⟨.defect,
    [⟨(75137/200000), (12457197/10000000), (577727/400000)⟩,
     ⟨(2692441/10000000), (360831/500000), (4351361/5000000)⟩],
    .empty⟩

theorem checked86 : row86.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row87 : ProjectionRecord :=
  ⟨.defect,
    [⟨(934733/2500000), (6178583/5000000), (1802483/1250000)⟩,
     ⟨(2696597/10000000), (7183009/10000000), (4371609/5000000)⟩],
    .empty⟩

theorem checked87 : row87.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row88 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3740999/10000000), (12287519/10000000), (3606129/2500000)⟩,
     ⟨(674389/2500000), (3575667/5000000), (4381021/5000000)⟩],
    .empty⟩

theorem checked88 : row88.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row89 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1871457/5000000), (763619/625000), (14428383/10000000)⟩,
     ⟨(2698191/10000000), (7119553/10000000), (438923/500000)⟩],
    .empty⟩

theorem checked89 : row89.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row90 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1872337/5000000), (6074161/5000000), (3607867/2500000)⟩,
     ⟨(2698819/10000000), (708767/1000000), (274831/312500)⟩],
    .empty⟩

theorem checked90 : row90.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row91 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3746279/10000000), (12078777/10000000), (3608443/2500000)⟩,
     ⟨(1349719/5000000), (3527843/5000000), (8810437/10000000)⟩],
    .empty⟩

theorem checked91 : row91.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row92 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149909/400000), (1200927/1000000), (144353/100000)⟩,
     ⟨(674949/2500000), (280667/400000), (882441/1000000)⟩],
    .empty⟩

theorem checked92 : row92.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row93 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3749013/10000000), (2984951/2500000), (14436053/10000000)⟩,
     ⟨(2697371/10000000), (6976963/10000000), (68912/78125)⟩],
    .empty⟩

theorem checked93 : row93.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row94 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3750139/10000000), (5935191/5000000), (3609009/2500000)⟩,
     ⟨(2694873/10000000), (867153/1250000), (881667/1000000)⟩],
    .empty⟩

theorem checked94 : row94.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row95 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3751103/10000000), (5900503/5000000), (14435251/10000000)⟩,
     ⟨(2692301/10000000), (3448731/5000000), (2203053/2500000)⟩],
    .empty⟩

theorem checked95 : row95.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row96 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3745347/10000000), (11731679/10000000), (14403193/10000000)⟩,
     ⟨(2686513/10000000), (428551/625000), (274631/312500)⟩],
    .empty⟩

theorem checked96 : row96.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row97 : ProjectionRecord :=
  ⟨.defect,
    [⟨(466457/1250000), (11662403/10000000), (2866841/2000000)⟩,
     ⟨(534757/2000000), (6813007/10000000), (8728771/10000000)⟩],
    .empty⟩

theorem checked97 : row97.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed006 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row84, checked84⟩
  | ⟨1, _⟩ => ⟨row85, checked85⟩
  | ⟨2, _⟩ => ⟨row86, checked86⟩
  | ⟨3, _⟩ => ⟨row87, checked87⟩
  | ⟨4, _⟩ => ⟨row88, checked88⟩
  | ⟨5, _⟩ => ⟨row89, checked89⟩
  | ⟨6, _⟩ => ⟨row90, checked90⟩
  | ⟨7, _⟩ => ⟨row91, checked91⟩
  | ⟨8, _⟩ => ⟨row92, checked92⟩
  | ⟨9, _⟩ => ⟨row93, checked93⟩
  | ⟨10, _⟩ => ⟨row94, checked94⟩
  | ⟨11, _⟩ => ⟨row95, checked95⟩
  | ⟨12, _⟩ => ⟨row96, checked96⟩
  | ⟨13, _⟩ => ⟨row97, checked97⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568433/2000000), (12268001/10000000), (10560103/10000000)⟩,
     ⟨(1615247/10000000), (3100259/5000000), (6125101/10000000)⟩],
    .empty⟩

theorem checked196 : row196.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(141799/500000), (2447477/2000000), (661693/625000)⟩,
     ⟨(161023/1000000), (6190679/10000000), (309189/500000)⟩],
    .empty⟩

theorem checked197 : row197.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2816259/10000000), (12141233/10000000), (5306403/5000000)⟩,
     ⟨(402641/2500000), (3071929/5000000), (6229361/10000000)⟩],
    .empty⟩

theorem checked198 : row198.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(559313/2000000), (12045011/10000000), (1329657/1250000)⟩,
     ⟨(5037/31250), (1524221/2500000), (3137189/5000000)⟩],
    .empty⟩

theorem checked199 : row199.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2776903/10000000), (477949/400000), (10660437/10000000)⟩,
     ⟨(403323/2500000), (6049761/10000000), (6318821/10000000)⟩],
    .empty⟩

theorem checked200 : row200.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(110291/400000), (11852381/10000000), (10682347/10000000)⟩,
     ⟨(403213/2500000), (3001247/5000000), (6345621/10000000)⟩],
    .empty⟩

theorem checked201 : row201.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2737687/10000000), (2351197/2000000), (5351493/5000000)⟩,
     ⟨(1611573/10000000), (743149/1250000), (1591177/2500000)⟩],
    .empty⟩

theorem checked202 : row202.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(135907/500000), (5829771/5000000), (2144471/2000000)⟩,
     ⟨(402577/2500000), (5885891/10000000), (6383403/10000000)⟩],
    .empty⟩

theorem checked203 : row203.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2698641/10000000), (578153/500000), (2685113/2500000)⟩,
     ⟨(804527/5000000), (5826611/10000000), (6401703/10000000)⟩],
    .empty⟩

theorem checked204 : row204.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2679191/10000000), (716659/625000), (67233/62500)⟩,
     ⟨(160591/1000000), (5767357/10000000), (1280983/2000000)⟩],
    .empty⟩

theorem checked205 : row205.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(664949/2500000), (1137/1000), (10772839/10000000)⟩,
     ⟨(100099/625000), (713517/1250000), (6399019/10000000)⟩],
    .empty⟩

theorem checked206 : row206.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1320477/5000000), (11275093/10000000), (2157509/2000000)⟩,
     ⟨(1597419/10000000), (1412523/2500000), (1278599/2000000)⟩,
     ⟨(394217/2500000), (2768229/5000000), (6193499/10000000)⟩],
    .empty⟩

theorem checked207 : row207.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row208 : ProjectionRecord :=
  ⟨.live,
    [⟨(1317371/5000000), (11212509/10000000), (5416499/5000000)⟩,
     ⟨(1601861/10000000), (5613233/10000000), (1276609/2000000)⟩,
     ⟨(792223/5000000), (5501879/10000000), (6209587/10000000)⟩,
     ⟨(39603/250000), (5499783/10000000), (6206039/10000000)⟩,
     ⟨(792057/5000000), (5499743/10000000), (1551493/2500000)⟩,
     ⟨(792057/5000000), (2749871/5000000), (620597/1000000)⟩,
     ⟨(792057/5000000), (2749871/5000000), (620597/1000000)⟩,
     ⟨(792057/5000000), (2749871/5000000), (620597/1000000)⟩],
    .live ⟨⟨(101719100486499223271/201710106228750000000), (99991005742250776729/196046827742500000000)⟩, ⟨(161368084983/159992804432), (78418731097/79996402216)⟩, ⟨(792057/5000000), (2749871/5000000), (620597/1000000)⟩⟩⟩

theorem checked208 : row208.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row209 : ProjectionRecord :=
  ⟨.live,
    [⟨(328649/1250000), (11161417/10000000), (10832817/10000000)⟩,
     ⟨(1600517/10000000), (5575249/10000000), (3167721/5000000)⟩,
     ⟨(1587689/10000000), (1366687/2500000), (3096023/5000000)⟩,
     ⟨(198431/1250000), (5465147/10000000), (6189349/10000000)⟩,
     ⟨(396861/2500000), (5465117/10000000), (3094649/5000000)⟩,
     ⟨(396861/2500000), (1366279/2500000), (6189297/10000000)⟩,
     ⟨(396861/2500000), (1366279/2500000), (6189297/10000000)⟩,
     ⟨(396861/2500000), (1366279/2500000), (6189297/10000000)⟩],
    .live ⟨⟨(101497395566499223271/201488401308750000000), (99991005742250776729/195825152822500000000)⟩, ⟨(161190721047/159992804432), (78330061129/79996402216)⟩, ⟨(396861/2500000), (1366279/2500000), (6189297/10000000)⟩⟩⟩

theorem checked209 : row209.check Seed.band00.val.rho (Seed.band00.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed014 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row196, checked196⟩
  | ⟨1, _⟩ => ⟨row197, checked197⟩
  | ⟨2, _⟩ => ⟨row198, checked198⟩
  | ⟨3, _⟩ => ⟨row199, checked199⟩
  | ⟨4, _⟩ => ⟨row200, checked200⟩
  | ⟨5, _⟩ => ⟨row201, checked201⟩
  | ⟨6, _⟩ => ⟨row202, checked202⟩
  | ⟨7, _⟩ => ⟨row203, checked203⟩
  | ⟨8, _⟩ => ⟨row204, checked204⟩
  | ⟨9, _⟩ => ⟨row205, checked205⟩
  | ⟨10, _⟩ => ⟨row206, checked206⟩
  | ⟨11, _⟩ => ⟨row207, checked207⟩
  | ⟨12, _⟩ => ⟨row208, checked208⟩
  | ⟨13, _⟩ => ⟨row209, checked209⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

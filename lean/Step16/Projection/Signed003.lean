module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row42 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2159839/5000000), (12509957/10000000), (3182669/2000000)⟩],
    .empty⟩

theorem checked42 : row42.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row43 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1080321/2500000), (6250821/5000000), (7956923/5000000)⟩],
    .empty⟩

theorem checked43 : row43.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row44 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1080699/2500000), (2498589/2000000), (7956959/5000000)⟩,
     ⟨(3181847/10000000), (1511781/2000000), (4836797/5000000)⟩],
    .empty⟩

theorem checked44 : row44.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row45 : ProjectionRecord :=
  ⟨.defect,
    [⟨(864843/2000000), (12466913/10000000), (7956781/5000000)⟩,
     ⟨(1591827/5000000), (188717/250000), (1938241/2000000)⟩],
    .empty⟩

theorem checked45 : row45.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row46 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2162769/5000000), (12416547/10000000), (795639/500000)⟩,
     ⟨(796131/2500000), (7525423/10000000), (9703001/10000000)⟩],
    .empty⟩

theorem checked46 : row46.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row47 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4326767/10000000), (12366211/10000000), (7955787/5000000)⟩,
     ⟨(1592693/5000000), (1500423/2000000), (1214329/1250000)⟩],
    .empty⟩

theorem checked47 : row47.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row48 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43279/100000), (6157953/5000000), (1988743/1250000)⟩,
     ⟨(1593119/5000000), (7478757/10000000), (9726097/10000000)⟩],
    .empty⟩

theorem checked48 : row48.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row49 : ProjectionRecord :=
  ⟨.defect,
    [⟨(541117/1250000), (383301/312500), (15907891/10000000)⟩,
     ⟨(3187081/10000000), (7455349/10000000), (1947479/2000000)⟩],
    .empty⟩

theorem checked49 : row49.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row50 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34639/80000), (381731/312500), (15905419/10000000)⟩,
     ⟨(398489/1250000), (1857973/2500000), (9748527/10000000)⟩],
    .empty⟩

theorem checked50 : row50.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row51 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4330717/10000000), (2433037/2000000), (15902527/10000000)⟩,
     ⟨(3187079/10000000), (7408387/10000000), (2437481/2500000)⟩],
    .empty⟩

theorem checked51 : row51.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row52 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4331461/10000000), (12115013/10000000), (15899217/10000000)⟩,
     ⟨(199083/625000), (3692073/5000000), (1218253/1250000)⟩],
    .empty⟩

theorem checked52 : row52.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row53 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2162497/5000000), (3016219/2500000), (15864501/10000000)⟩,
     ⟨(3180071/10000000), (7354327/10000000), (9722259/10000000)⟩],
    .empty⟩

theorem checked53 : row53.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row54 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4314033/10000000), (480591/400000), (7905107/5000000)⟩,
     ⟨(1586197/5000000), (7323583/10000000), (9685813/10000000)⟩],
    .empty⟩

theorem checked54 : row54.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row55 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4278609/10000000), (11928951/10000000), (15722913/10000000)⟩,
     ⟨(316137/1000000), (7288067/10000000), (192757/200000)⟩],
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

end Sharp.Step16.Projection

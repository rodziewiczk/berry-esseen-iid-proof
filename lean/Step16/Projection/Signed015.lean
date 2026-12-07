module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(309301/1250000), (11987193/10000000), (9892511/10000000)⟩,
     ⟨(1338601/10000000), (5893797/10000000), (2840061/5000000)⟩],
    .empty⟩

theorem checked210 : row210.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2473367/10000000), (5990551/5000000), (992031/1000000)⟩,
     ⟨(333829/2500000), (589757/1000000), (5726627/10000000)⟩],
    .empty⟩

theorem checked211 : row211.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(153639/625000), (5951439/5000000), (994689/1000000)⟩,
     ⟨(1327861/10000000), (5861023/10000000), (5769969/10000000)⟩],
    .empty⟩

theorem checked212 : row212.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2439633/10000000), (737927/625000), (9972249/10000000)⟩,
     ⟨(1319389/10000000), (2907207/5000000), (5812133/10000000)⟩],
    .empty⟩

theorem checked213 : row213.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2421059/10000000), (5855333/5000000), (9996383/10000000)⟩,
     ⟨(1319177/10000000), (2883811/5000000), (5853767/10000000)⟩],
    .empty⟩

theorem checked214 : row214.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(480501/2000000), (2322877/2000000), (2504823/2500000)⟩,
     ⟨(659247/5000000), (1430163/2500000), (5881989/10000000)⟩],
    .empty⟩

theorem checked215 : row215.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1191987/5000000), (2879499/2500000), (2510243/2500000)⟩,
     ⟨(658473/5000000), (2831619/5000000), (236041/400000)⟩],
    .empty⟩

theorem checked216 : row216.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2365471/10000000), (2284301/2000000), (10061423/10000000)⟩,
     ⟨(657709/5000000), (280193/500000), (2959837/5000000)⟩],
    .empty⟩

theorem checked217 : row217.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2347421/10000000), (11326523/10000000), (5040481/5000000)⟩,
     ⟨(657047/5000000), (2772769/5000000), (2969173/5000000)⟩],
    .empty⟩

theorem checked218 : row218.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2341367/10000000), (2252973/2000000), (5065009/5000000)⟩,
     ⟨(264557/2000000), (5509459/10000000), (1193689/2000000)⟩],
    .empty⟩

theorem checked219 : row219.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(146001/625000), (140191/125000), (5094551/5000000)⟩,
     ⟨(1330357/10000000), (684203/1250000), (5988597/10000000)⟩],
    .empty⟩

theorem checked220 : row220.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1165311/5000000), (1116511/1000000), (10247073/10000000)⟩,
     ⟨(1337853/10000000), (2718869/5000000), (6008051/10000000)⟩],
    .empty⟩

theorem checked221 : row221.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2325191/10000000), (11114361/10000000), (5144631/5000000)⟩,
     ⟨(10737/80000), (5401807/10000000), (187497/312500)⟩,
     ⟨(664023/5000000), (1059299/2000000), (5837319/10000000)⟩],
    .empty⟩

theorem checked222 : row222.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row223 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2299591/10000000), (5514147/5000000), (10233511/10000000)⟩,
     ⟨(670001/5000000), (5363383/10000000), (5938821/10000000)⟩],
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

end Sharp.Step16.Projection

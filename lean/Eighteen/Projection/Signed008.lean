module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22528/78125), (2449433/2000000), (826441/625000)⟩],
    .empty⟩

theorem checked112 : row112.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(144301/500000), (12236653/10000000), (2646983/2000000)⟩],
    .empty⟩

theorem checked113 : row113.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(180519/625000), (12166931/10000000), (3311433/2500000)⟩],
    .empty⟩

theorem checked114 : row114.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445217/5000000), (6043891/5000000), (13255507/10000000)⟩],
    .empty⟩

theorem checked115 : row115.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1446203/5000000), (6004317/5000000), (2652849/2000000)⟩],
    .empty⟩

theorem checked116 : row116.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2894217/10000000), (2982373/2500000), (13271949/10000000)⟩],
    .empty⟩

theorem checked117 : row117.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2880101/10000000), (11822327/10000000), (3312949/2500000)⟩],
    .empty⟩

theorem checked118 : row118.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2881583/10000000), (587159/500000), (2651497/2000000)⟩],
    .empty⟩

theorem checked119 : row119.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1441449/5000000), (233281/200000), (13262149/10000000)⟩],
    .empty⟩

theorem checked120 : row120.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2884041/10000000), (5792471/5000000), (13265791/10000000)⟩],
    .empty⟩

theorem checked121 : row121.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(721253/2500000), (11505859/10000000), (2653683/2000000)⟩],
    .empty⟩

theorem checked122 : row122.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2885807/10000000), (2285361/2000000), (6635013/5000000)⟩,
     ⟨(2041897/10000000), (805861/1250000), (8003671/10000000)⟩],
    .empty⟩

theorem checked123 : row123.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45073/156250), (2269557/2000000), (13260853/10000000)⟩,
     ⟨(2038257/10000000), (6401741/10000000), (7992637/10000000)⟩],
    .empty⟩

theorem checked124 : row124.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(717969/2500000), (352173/312500), (13186633/10000000)⟩,
     ⟨(202937/1000000), (6355151/10000000), (1985513/2500000)⟩],
    .empty⟩

theorem checked125 : row125.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed008 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row112, checked112⟩
  | ⟨1, _⟩ => ⟨row113, checked113⟩
  | ⟨2, _⟩ => ⟨row114, checked114⟩
  | ⟨3, _⟩ => ⟨row115, checked115⟩
  | ⟨4, _⟩ => ⟨row116, checked116⟩
  | ⟨5, _⟩ => ⟨row117, checked117⟩
  | ⟨6, _⟩ => ⟨row118, checked118⟩
  | ⟨7, _⟩ => ⟨row119, checked119⟩
  | ⟨8, _⟩ => ⟨row120, checked120⟩
  | ⟨9, _⟩ => ⟨row121, checked121⟩
  | ⟨10, _⟩ => ⟨row122, checked122⟩
  | ⟨11, _⟩ => ⟨row123, checked123⟩
  | ⟨12, _⟩ => ⟨row124, checked124⟩
  | ⟨13, _⟩ => ⟨row125, checked125⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

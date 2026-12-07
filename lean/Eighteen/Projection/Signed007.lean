module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row98 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1524851/5000000), (1227777/1000000), (13727711/10000000)⟩],
    .empty⟩

theorem checked98 : row98.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row99 : ProjectionRecord :=
  ⟨.defect,
    [⟨(763033/2500000), (3066987/2500000), (13737683/10000000)⟩],
    .empty⟩

theorem checked99 : row99.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(152721/500000), (12211091/10000000), (6873363/5000000)⟩],
    .empty⟩

theorem checked100 : row100.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3056563/10000000), (6068487/5000000), (13754841/10000000)⟩],
    .empty⟩

theorem checked101 : row101.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1521397/5000000), (1203523/1000000), (13735749/10000000)⟩],
    .empty⟩

theorem checked102 : row102.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3044641/10000000), (11961103/10000000), (13742063/10000000)⟩],
    .empty⟩

theorem checked103 : row103.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(47599/156250), (2971747/2500000), (6873729/5000000)⟩],
    .empty⟩

theorem checked104 : row104.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3047877/10000000), (5906443/5000000), (6875969/5000000)⟩],
    .empty⟩

theorem checked105 : row105.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1524631/5000000), (5869401/5000000), (2751101/2000000)⟩],
    .empty⟩

theorem checked106 : row106.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(305049/1000000), (11664739/10000000), (3439541/2500000)⟩],
    .empty⟩

theorem checked107 : row107.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1525779/5000000), (115907/100000), (13759917/10000000)⟩],
    .empty⟩

theorem checked108 : row108.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(610493/2000000), (719793/625000), (13760767/10000000)⟩],
    .empty⟩

theorem checked109 : row109.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1524737/5000000), (2860677/2500000), (858779/625000)⟩,
     ⟨(272159/1250000), (656321/1000000), (165923/200000)⟩],
    .empty⟩

theorem checked110 : row110.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(607419/2000000), (11370297/10000000), (1366923/1000000)⟩,
     ⟨(135549/625000), (260781/400000), (2062063/2500000)⟩],
    .empty⟩

theorem checked111 : row111.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed007 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row98, checked98⟩
  | ⟨1, _⟩ => ⟨row99, checked99⟩
  | ⟨2, _⟩ => ⟨row100, checked100⟩
  | ⟨3, _⟩ => ⟨row101, checked101⟩
  | ⟨4, _⟩ => ⟨row102, checked102⟩
  | ⟨5, _⟩ => ⟨row103, checked103⟩
  | ⟨6, _⟩ => ⟨row104, checked104⟩
  | ⟨7, _⟩ => ⟨row105, checked105⟩
  | ⟨8, _⟩ => ⟨row106, checked106⟩
  | ⟨9, _⟩ => ⟨row107, checked107⟩
  | ⟨10, _⟩ => ⟨row108, checked108⟩
  | ⟨11, _⟩ => ⟨row109, checked109⟩
  | ⟨12, _⟩ => ⟨row110, checked110⟩
  | ⟨13, _⟩ => ⟨row111, checked111⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

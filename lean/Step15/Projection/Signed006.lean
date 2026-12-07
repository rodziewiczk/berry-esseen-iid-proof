module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row84 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4096509/10000000), (505713/400000), (14556497/10000000)⟩,
     ⟨(2919287/10000000), (7328779/10000000), (8737733/10000000)⟩],
    .empty⟩

theorem checked84 : row84.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row85 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4099187/10000000), (1579037/1250000), (3640811/2500000)⟩,
     ⟨(36553/125000), (7328679/10000000), (8783013/10000000)⟩],
    .empty⟩

theorem checked85 : row85.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row86 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1025427/2500000), (12588811/10000000), (36423/25000)⟩,
     ⟨(2929301/10000000), (3655477/5000000), (1765551/2000000)⟩],
    .empty⟩

theorem checked86 : row86.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row87 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4080877/10000000), (12486757/10000000), (908983/625000)⟩,
     ⟨(2933791/10000000), (3638387/5000000), (8867503/10000000)⟩],
    .empty⟩

theorem checked87 : row87.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row88 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4083079/10000000), (12417093/10000000), (14548159/10000000)⟩,
     ⟨(146747/500000), (57959/80000), (1777281/2000000)⟩],
    .empty⟩

theorem checked88 : row88.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row89 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2042559/5000000), (617373/500000), (14551807/10000000)⟩,
     ⟨(2935737/10000000), (1803217/2500000), (69554/78125)⟩],
    .empty⟩

theorem checked89 : row89.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row90 : ProjectionRecord :=
  ⟨.defect,
    [⟨(255437/625000), (12277861/10000000), (7277337/5000000)⟩,
     ⟨(117461/400000), (3590377/5000000), (4459563/5000000)⟩],
    .empty⟩

theorem checked90 : row90.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row91 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4088699/10000000), (1526037/1250000), (3639191/2500000)⟩,
     ⟨(29373/100000), (7148537/10000000), (4467523/5000000)⟩],
    .empty⟩

theorem checked91 : row91.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row92 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4090237/10000000), (1213877/1000000), (22747/15625)⟩,
     ⟨(45903/156250), (142183/200000), (8949101/10000000)⟩],
    .empty⟩

theorem checked92 : row92.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row93 : ProjectionRecord :=
  ⟨.defect,
    [⟨(818321/2000000), (2413857/2000000), (454957/312500)⟩,
     ⟨(1467643/5000000), (353459/500000), (4472823/5000000)⟩],
    .empty⟩

theorem checked93 : row93.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row94 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4092801/10000000), (11999843/10000000), (9099/6250)⟩,
     ⟨(2932701/10000000), (351459/500000), (4470897/5000000)⟩],
    .empty⟩

theorem checked94 : row94.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row95 : ProjectionRecord :=
  ⟨.defect,
    [⟨(31983/78125), (5965223/5000000), (14557411/10000000)⟩,
     ⟨(586007/2000000), (218411/312500), (1787509/2000000)⟩],
    .empty⟩

theorem checked95 : row95.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row96 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2043829/5000000), (5930549/5000000), (7262623/5000000)⟩,
     ⟨(730051/2500000), (6946007/10000000), (8900213/10000000)⟩],
    .empty⟩

theorem checked96 : row96.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row97 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1018251/2500000), (58959/50000), (7228133/5000000)⟩,
     ⟨(363147/1250000), (690111/1000000), (138053/156250)⟩],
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

end Sharp.Step15.Projection

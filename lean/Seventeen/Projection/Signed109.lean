module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4205389/10000000), (15154601/10000000), (15356731/10000000)⟩],
    .empty⟩

theorem checked1526 : row1526.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2116783/5000000), (2994251/2000000), (15437791/10000000)⟩],
    .empty⟩

theorem checked1527 : row1527.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1064761/2500000), (7341677/5000000), (7751983/5000000)⟩],
    .empty⟩

theorem checked1528 : row1528.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1070401/2500000), (575771/400000), (7777717/5000000)⟩],
    .empty⟩

theorem checked1529 : row1529.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4301049/10000000), (2820837/2000000), (3898099/2500000)⟩],
    .empty⟩

theorem checked1530 : row1530.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4317211/10000000), (13813253/10000000), (15615069/10000000)⟩],
    .empty⟩

theorem checked1531 : row1531.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(541243/1250000), (13521651/10000000), (15623687/10000000)⟩],
    .empty⟩

theorem checked1532 : row1532.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2169563/5000000), (13229551/10000000), (3123699/2000000)⟩],
    .empty⟩

theorem checked1533 : row1533.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4324031/10000000), (2581829/2000000), (15573973/10000000)⟩],
    .empty⟩

theorem checked1534 : row1534.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(540729/1250000), (1577061/1250000), (3885517/2500000)⟩],
    .empty⟩

theorem checked1535 : row1535.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2161921/5000000), (12329753/10000000), (1549713/1000000)⟩],
    .empty⟩

theorem checked1536 : row1536.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(215019/500000), (12032029/10000000), (15417927/10000000)⟩],
    .empty⟩

theorem checked1537 : row1537.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(108401/250000), (5933597/5000000), (3099577/2000000)⟩],
    .empty⟩

theorem checked1538 : row1538.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1539 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(433013/1000000), (5854023/5000000), (15438433/10000000)⟩],
    .empty⟩

theorem checked1539 : row1539.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed109 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1526, checked1526⟩
  | ⟨1, _⟩ => ⟨row1527, checked1527⟩
  | ⟨2, _⟩ => ⟨row1528, checked1528⟩
  | ⟨3, _⟩ => ⟨row1529, checked1529⟩
  | ⟨4, _⟩ => ⟨row1530, checked1530⟩
  | ⟨5, _⟩ => ⟨row1531, checked1531⟩
  | ⟨6, _⟩ => ⟨row1532, checked1532⟩
  | ⟨7, _⟩ => ⟨row1533, checked1533⟩
  | ⟨8, _⟩ => ⟨row1534, checked1534⟩
  | ⟨9, _⟩ => ⟨row1535, checked1535⟩
  | ⟨10, _⟩ => ⟨row1536, checked1536⟩
  | ⟨11, _⟩ => ⟨row1537, checked1537⟩
  | ⟨12, _⟩ => ⟨row1538, checked1538⟩
  | ⟨13, _⟩ => ⟨row1539, checked1539⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

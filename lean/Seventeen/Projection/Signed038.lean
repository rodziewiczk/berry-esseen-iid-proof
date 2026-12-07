module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4749751/10000000), (13526211/10000000), (437323/250000)⟩],
    .empty⟩

theorem checked532 : row532.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4755753/10000000), (3371421/2500000), (8746747/5000000)⟩],
    .empty⟩

theorem checked533 : row533.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2380573/5000000), (13363407/10000000), (17491483/10000000)⟩],
    .empty⟩

theorem checked534 : row534.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4765921/10000000), (2648243/2000000), (17486911/10000000)⟩],
    .empty⟩

theorem checked535 : row535.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(596259/1250000), (13119121/10000000), (8739899/5000000)⟩],
    .empty⟩

theorem checked536 : row536.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4773591/10000000), (649857/500000), (17470169/10000000)⟩],
    .empty⟩

theorem checked537 : row537.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(597059/1250000), (12875283/10000000), (8729023/5000000)⟩],
    .empty⟩

theorem checked538 : row538.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4760253/10000000), (2545377/2000000), (17419603/10000000)⟩],
    .empty⟩

theorem checked539 : row539.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2380921/5000000), (2521063/2000000), (870131/500000)⟩],
    .empty⟩

theorem checked540 : row540.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4762779/10000000), (1248391/1000000), (1738321/1000000)⟩],
    .empty⟩

theorem checked541 : row541.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2381529/5000000), (6182533/5000000), (17361399/10000000)⟩],
    .empty⟩

theorem checked542 : row542.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2381339/5000000), (765579/625000), (17337209/10000000)⟩],
    .empty⟩

theorem checked543 : row543.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4761607/10000000), (1516701/1250000), (17310557/10000000)⟩],
    .empty⟩

theorem checked544 : row544.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4703571/10000000), (2996471/2500000), (8560891/5000000)⟩],
    .empty⟩

theorem checked545 : row545.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed038 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row532, checked532⟩
  | ⟨1, _⟩ => ⟨row533, checked533⟩
  | ⟨2, _⟩ => ⟨row534, checked534⟩
  | ⟨3, _⟩ => ⟨row535, checked535⟩
  | ⟨4, _⟩ => ⟨row536, checked536⟩
  | ⟨5, _⟩ => ⟨row537, checked537⟩
  | ⟨6, _⟩ => ⟨row538, checked538⟩
  | ⟨7, _⟩ => ⟨row539, checked539⟩
  | ⟨8, _⟩ => ⟨row540, checked540⟩
  | ⟨9, _⟩ => ⟨row541, checked541⟩
  | ⟨10, _⟩ => ⟨row542, checked542⟩
  | ⟨11, _⟩ => ⟨row543, checked543⟩
  | ⟨12, _⟩ => ⟨row544, checked544⟩
  | ⟨13, _⟩ => ⟨row545, checked545⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

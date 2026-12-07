module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2564661/5000000), (545391/400000), (8796857/5000000)⟩],
    .empty⟩

theorem checked532 : row532.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5135709/10000000), (13594019/10000000), (17593951/10000000)⟩],
    .empty⟩

theorem checked533 : row533.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5141447/10000000), (13471633/10000000), (1759161/1000000)⟩],
    .empty⟩

theorem checked534 : row534.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514653/1000000), (13349331/10000000), (8793357/5000000)⟩],
    .empty⟩

theorem checked535 : row535.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5150947/10000000), (6613563/5000000), (4394821/2500000)⟩],
    .empty⟩

theorem checked536 : row536.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1288673/2500000), (1638129/1250000), (17569343/10000000)⟩],
    .empty⟩

theorem checked537 : row537.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5157757/10000000), (12983061/10000000), (3511383/2000000)⟩],
    .empty⟩

theorem checked538 : row538.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1284793/2500000), (513319/400000), (4379181/2500000)⟩],
    .empty⟩

theorem checked539 : row539.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2570431/5000000), (1588911/1250000), (17499451/10000000)⟩],
    .empty⟩

theorem checked540 : row540.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2570929/5000000), (3147441/2500000), (17479759/10000000)⟩],
    .empty⟩

theorem checked541 : row541.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2571077/5000000), (6234207/5000000), (17457671/10000000)⟩,
     ⟨(1829297/5000000), (7670493/10000000), (10508139/10000000)⟩],
    .empty⟩

theorem checked542 : row542.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1285437/2500000), (308757/250000), (1743321/1000000)⟩,
     ⟨(3653289/10000000), (11874/15625), (10490629/10000000)⟩],
    .empty⟩

theorem checked543 : row543.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2570303/5000000), (6117249/5000000), (8703147/5000000)⟩,
     ⟨(3647647/10000000), (47051/62500), (327239/312500)⟩],
    .empty⟩

theorem checked544 : row544.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(634599/1250000), (3021067/2500000), (4303827/2500000)⟩,
     ⟨(3622781/10000000), (7449023/10000000), (2589039/2500000)⟩],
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

end Sharp.Step16.Projection

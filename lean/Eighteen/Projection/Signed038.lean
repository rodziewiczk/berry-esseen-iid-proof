module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(55313/125000), (13435221/10000000), (17406689/10000000)⟩],
    .empty⟩

theorem checked532 : row532.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4430003/10000000), (13396553/10000000), (543891/312500)⟩],
    .empty⟩

theorem checked533 : row533.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(110859/250000), (6637161/5000000), (4349911/2500000)⟩],
    .empty⟩

theorem checked534 : row534.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2219051/5000000), (822011/625000), (17392111/10000000)⟩],
    .empty⟩

theorem checked535 : row535.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4441223/10000000), (814383/625000), (1086371/625000)⟩],
    .empty⟩

theorem checked536 : row536.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2221859/5000000), (1290819/1000000), (3473829/2000000)⟩],
    .empty⟩

theorem checked537 : row537.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4445581/10000000), (1598297/1250000), (17353761/10000000)⟩],
    .empty⟩

theorem checked538 : row538.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(35443/80000), (12639349/10000000), (4328291/2500000)⟩],
    .empty⟩

theorem checked539 : row539.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(55387/125000), (12517819/10000000), (17292721/10000000)⟩],
    .empty⟩

theorem checked540 : row540.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(44309/100000), (99179/80000), (17269759/10000000)⟩],
    .empty⟩

theorem checked541 : row541.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4430193/10000000), (307037/250000), (17244303/10000000)⟩],
    .empty⟩

theorem checked542 : row542.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4428837/10000000), (12165719/10000000), (17216377/10000000)⟩],
    .empty⟩

theorem checked543 : row543.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(275397/625000), (2403983/2000000), (17157813/10000000)⟩],
    .empty⟩

theorem checked544 : row544.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(437267/1000000), (5952229/5000000), (8497389/5000000)⟩],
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

end Sharp.Eighteen.Projection

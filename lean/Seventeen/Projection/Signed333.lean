module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5007409/5000000), (20744609/10000000), (11962019/5000000)⟩],
    .empty⟩

theorem checked4662 : row4662.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(641737/625000), (20287339/10000000), (6045689/2500000)⟩],
    .empty⟩

theorem checked4663 : row4663.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(522643/500000), (19697119/10000000), (1520169/625000)⟩],
    .empty⟩

theorem checked4664 : row4664.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10644451/10000000), (956263/500000), (1221003/500000)⟩],
    .empty⟩

theorem checked4665 : row4665.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10774911/10000000), (18517379/10000000), (1221393/500000)⟩],
    .empty⟩

theorem checked4666 : row4666.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10875639/10000000), (17903021/10000000), (12187351/5000000)⟩],
    .empty⟩

theorem checked4667 : row4667.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2182567/2000000), (17255967/10000000), (6060017/2500000)⟩],
    .empty⟩

theorem checked4668 : row4668.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1368957/1250000), (3326631/2000000), (24074739/10000000)⟩],
    .empty⟩

theorem checked4669 : row4669.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10922741/10000000), (7989427/5000000), (5958001/2500000)⟩],
    .empty⟩

theorem checked4670 : row4670.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2173619/2000000), (7677873/5000000), (5886249/2500000)⟩],
    .empty⟩

theorem checked4671 : row4671.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10899443/10000000), (14896757/10000000), (2934703/1250000)⟩],
    .empty⟩

theorem checked4672 : row4672.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2736077/2500000), (14514809/10000000), (47119/20000)⟩],
    .empty⟩

theorem checked4673 : row4673.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4674 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2731179/2500000), (1408437/1000000), (11781121/5000000)⟩],
    .empty⟩

theorem checked4674 : row4674.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4675 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10706139/10000000), (13636553/10000000), (11595743/5000000)⟩],
    .empty⟩

theorem checked4675 : row4675.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed333 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4662, checked4662⟩
  | ⟨1, _⟩ => ⟨row4663, checked4663⟩
  | ⟨2, _⟩ => ⟨row4664, checked4664⟩
  | ⟨3, _⟩ => ⟨row4665, checked4665⟩
  | ⟨4, _⟩ => ⟨row4666, checked4666⟩
  | ⟨5, _⟩ => ⟨row4667, checked4667⟩
  | ⟨6, _⟩ => ⟨row4668, checked4668⟩
  | ⟨7, _⟩ => ⟨row4669, checked4669⟩
  | ⟨8, _⟩ => ⟨row4670, checked4670⟩
  | ⟨9, _⟩ => ⟨row4671, checked4671⟩
  | ⟨10, _⟩ => ⟨row4672, checked4672⟩
  | ⟨11, _⟩ => ⟨row4673, checked4673⟩
  | ⟨12, _⟩ => ⟨row4674, checked4674⟩
  | ⟨13, _⟩ => ⟨row4675, checked4675⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

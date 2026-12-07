module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1161893/1250000), (5148697/2500000), (2972897/1250000)⟩],
    .empty⟩

theorem checked4662 : row4662.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4765573/5000000), (20136559/10000000), (2404311/1000000)⟩],
    .empty⟩

theorem checked4663 : row4663.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9705581/10000000), (4886781/2500000), (24185941/10000000)⟩],
    .empty⟩

theorem checked4664 : row4664.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9884211/10000000), (4743621/2500000), (12142277/5000000)⟩],
    .empty⟩

theorem checked4665 : row4665.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2501777/2500000), (9183641/5000000), (24294797/10000000)⟩],
    .empty⟩

theorem checked4666 : row4666.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2020393/2000000), (17753561/10000000), (2424387/1000000)⟩],
    .empty⟩

theorem checked4667 : row4667.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(316839/312500), (8554297/5000000), (12056297/5000000)⟩],
    .empty⟩

theorem checked4668 : row4668.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10175347/10000000), (16486371/10000000), (23949089/10000000)⟩],
    .empty⟩

theorem checked4669 : row4669.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10150509/10000000), (7919723/5000000), (740929/312500)⟩],
    .empty⟩

theorem checked4670 : row4670.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10100803/10000000), (15218371/10000000), (23425449/10000000)⟩],
    .empty⟩

theorem checked4671 : row4671.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2533119/2500000), (7380707/5000000), (23360621/10000000)⟩],
    .empty⟩

theorem checked4672 : row4672.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5088227/5000000), (112347/78125), (23444087/10000000)⟩],
    .empty⟩

theorem checked4673 : row4673.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10162007/10000000), (13952827/10000000), (234499/100000)⟩],
    .empty⟩

theorem checked4674 : row4674.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(62249/62500), (168849/125000), (23081211/10000000)⟩],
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

end Sharp.Eighteen.Projection

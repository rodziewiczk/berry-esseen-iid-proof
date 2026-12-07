module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11861797/10000000), (422583/200000), (24286209/10000000)⟩],
    .empty⟩

theorem checked4662 : row4662.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12157417/10000000), (20674077/10000000), (4908343/2000000)⟩],
    .empty⟩

theorem checked4663 : row4663.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12368203/10000000), (20081767/10000000), (12337167/5000000)⟩],
    .empty⟩

theorem checked4664 : row4664.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12592331/10000000), (9755813/5000000), (6192089/2500000)⟩],
    .empty⟩

theorem checked4665 : row4665.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12741111/10000000), (9450967/5000000), (24769947/10000000)⟩],
    .empty⟩

theorem checked4666 : row4666.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514243/400000), (1142867/625000), (24711121/10000000)⟩],
    .empty⟩

theorem checked4667 : row4667.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12892899/10000000), (881681/500000), (24568083/10000000)⟩],
    .empty⟩

theorem checked4668 : row4668.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12937371/10000000), (8504621/5000000), (4879623/2000000)⟩],
    .empty⟩

theorem checked4669 : row4669.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6448499/5000000), (8173651/5000000), (24146907/10000000)⟩],
    .empty⟩

theorem checked4670 : row4670.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12829283/10000000), (1963541/1250000), (4770617/2000000)⟩,
     ⟨(7382511/10000000), (4643067/5000000), (13995527/10000000)⟩],
    .empty⟩

theorem checked4671 : row4671.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12858383/10000000), (762213/500000), (2972413/1250000)⟩,
     ⟨(7385961/10000000), (560571/625000), (3458753/2500000)⟩],
    .empty⟩

theorem checked4672 : row4672.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6452167/5000000), (14860039/10000000), (23857253/10000000)⟩,
     ⟨(7380637/10000000), (2165873/2500000), (13672671/10000000)⟩],
    .empty⟩

theorem checked4673 : row4673.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12869677/10000000), (115381/80000), (23852373/10000000)⟩,
     ⟨(3673997/5000000), (417359/500000), (2690621/2000000)⟩],
    .empty⟩

theorem checked4674 : row4674.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4675 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(157611/125000), (13967679/10000000), (11738259/5000000)⟩],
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

end Sharp.Step15.Projection

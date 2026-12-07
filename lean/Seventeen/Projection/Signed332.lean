module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11044033/10000000), (10527549/5000000), (25767677/10000000)⟩],
    .empty⟩

theorem checked4648 : row4648.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2818631/2500000), (4102871/2000000), (12959711/5000000)⟩],
    .empty⟩

theorem checked4649 : row4649.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(715329/625000), (19915821/10000000), (25977963/10000000)⟩],
    .empty⟩

theorem checked4650 : row4650.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(463487/400000), (9654617/5000000), (25972343/10000000)⟩],
    .empty⟩

theorem checked4651 : row4651.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11698859/10000000), (18696079/10000000), (12952971/5000000)⟩],
    .empty⟩

theorem checked4652 : row4652.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11779381/10000000), (1129863/625000), (12891031/5000000)⟩],
    .empty⟩

theorem checked4653 : row4653.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5897693/5000000), (8714243/5000000), (1279043/500000)⟩],
    .empty⟩

theorem checked4654 : row4654.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2944007/2500000), (838701/500000), (25326489/10000000)⟩],
    .empty⟩

theorem checked4655 : row4655.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11729119/10000000), (8063619/5000000), (250271/100000)⟩],
    .empty⟩

theorem checked4656 : row4656.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2329583/2000000), (15494463/10000000), (2468039/1000000)⟩],
    .empty⟩

theorem checked4657 : row4657.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11540361/10000000), (743593/500000), (4858821/2000000)⟩],
    .empty⟩

theorem checked4658 : row4658.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1148063/1000000), (14365967/10000000), (24080343/10000000)⟩],
    .empty⟩

theorem checked4659 : row4659.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4660 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11444423/10000000), (697283/500000), (1503219/625000)⟩],
    .empty⟩

theorem checked4660 : row4660.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4661 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11177743/10000000), (13511549/10000000), (2949321/1250000)⟩],
    .empty⟩

theorem checked4661 : row4661.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed332 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4648, checked4648⟩
  | ⟨1, _⟩ => ⟨row4649, checked4649⟩
  | ⟨2, _⟩ => ⟨row4650, checked4650⟩
  | ⟨3, _⟩ => ⟨row4651, checked4651⟩
  | ⟨4, _⟩ => ⟨row4652, checked4652⟩
  | ⟨5, _⟩ => ⟨row4653, checked4653⟩
  | ⟨6, _⟩ => ⟨row4654, checked4654⟩
  | ⟨7, _⟩ => ⟨row4655, checked4655⟩
  | ⟨8, _⟩ => ⟨row4656, checked4656⟩
  | ⟨9, _⟩ => ⟨row4657, checked4657⟩
  | ⟨10, _⟩ => ⟨row4658, checked4658⟩
  | ⟨11, _⟩ => ⟨row4659, checked4659⟩
  | ⟨12, _⟩ => ⟨row4660, checked4660⟩
  | ⟨13, _⟩ => ⟨row4661, checked4661⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

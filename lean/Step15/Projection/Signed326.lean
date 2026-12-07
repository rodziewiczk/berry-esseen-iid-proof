module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20609673/10000000), (21463267/10000000), (37114897/10000000)⟩],
    .empty⟩

theorem checked4564 : row4564.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20562867/10000000), (5230567/2500000), (36669563/10000000)⟩],
    .empty⟩

theorem checked4565 : row4565.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20493621/10000000), (10192303/5000000), (3619913/1000000)⟩],
    .empty⟩

theorem checked4566 : row4566.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20395823/10000000), (3969233/2000000), (35701493/10000000)⟩],
    .empty⟩

theorem checked4567 : row4567.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4044297/2000000), (301153/156250), (281211/80000)⟩],
    .empty⟩

theorem checked4568 : row4568.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5005449/2500000), (4675843/2500000), (2161149/625000)⟩,
     ⟨(3331349/2500000), (2668597/2000000), (22222381/10000000)⟩],
    .empty⟩

theorem checked4569 : row4569.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19844171/10000000), (1816753/1000000), (17004683/5000000)⟩,
     ⟨(3305093/2500000), (129499/100000), (21809059/10000000)⟩],
    .empty⟩

theorem checked4570 : row4570.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3919129/2000000), (8802759/5000000), (4174257/1250000)⟩,
     ⟨(6545971/5000000), (12552803/10000000), (10678569/5000000)⟩],
    .empty⟩

theorem checked4571 : row4571.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19324949/10000000), (17062309/10000000), (32759887/10000000)⟩,
     ⟨(12945917/10000000), (2431259/2000000), (20884997/10000000)⟩],
    .empty⟩

theorem checked4572 : row4572.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1189581/625000), (3304541/2000000), (32108067/10000000)⟩,
     ⟨(12785097/10000000), (2352481/2000000), (4078993/2000000)⟩],
    .empty⟩

theorem checked4573 : row4573.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18683457/10000000), (7981017/5000000), (15709377/5000000)⟩,
     ⟨(6301929/5000000), (5683893/5000000), (19873781/10000000)⟩],
    .empty⟩

theorem checked4574 : row4574.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9177233/5000000), (15431987/10000000), (15367707/5000000)⟩,
     ⟨(12417071/10000000), (10981671/10000000), (151187/78125)⟩],
    .empty⟩

theorem checked4575 : row4575.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2232327/1250000), (595331/400000), (3731031/1250000)⟩,
     ⟨(6068059/5000000), (2645539/2500000), (9318907/5000000)⟩],
    .empty⟩

theorem checked4576 : row4576.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4577 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(17021413/10000000), (7182597/5000000), (7100409/2500000)⟩],
    .empty⟩

theorem checked4577 : row4577.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed326 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4564, checked4564⟩
  | ⟨1, _⟩ => ⟨row4565, checked4565⟩
  | ⟨2, _⟩ => ⟨row4566, checked4566⟩
  | ⟨3, _⟩ => ⟨row4567, checked4567⟩
  | ⟨4, _⟩ => ⟨row4568, checked4568⟩
  | ⟨5, _⟩ => ⟨row4569, checked4569⟩
  | ⟨6, _⟩ => ⟨row4570, checked4570⟩
  | ⟨7, _⟩ => ⟨row4571, checked4571⟩
  | ⟨8, _⟩ => ⟨row4572, checked4572⟩
  | ⟨9, _⟩ => ⟨row4573, checked4573⟩
  | ⟨10, _⟩ => ⟨row4574, checked4574⟩
  | ⟨11, _⟩ => ⟨row4575, checked4575⟩
  | ⟨12, _⟩ => ⟨row4576, checked4576⟩
  | ⟨13, _⟩ => ⟨row4577, checked4577⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

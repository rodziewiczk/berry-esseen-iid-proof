module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2204183/2500000), (517367/250000), (8319563/5000000)⟩],
    .empty⟩

theorem checked4746 : row4746.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8948009/10000000), (20686221/10000000), (17190519/10000000)⟩],
    .empty⟩

theorem checked4747 : row4747.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2222993/2500000), (20257101/10000000), (17663939/10000000)⟩],
    .empty⟩

theorem checked4748 : row4748.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2208869/2500000), (991423/500000), (18086631/10000000)⟩],
    .empty⟩

theorem checked4749 : row4749.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8857591/10000000), (9806507/5000000), (3733963/2000000)⟩],
    .empty⟩

theorem checked4750 : row4750.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(221419/250000), (486961/250000), (9656733/5000000)⟩],
    .empty⟩

theorem checked4751 : row4751.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(564911/625000), (3867247/2000000), (19937273/10000000)⟩],
    .empty⟩

theorem checked4752 : row4752.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4651391/5000000), (9569239/5000000), (2561329/1250000)⟩],
    .empty⟩

theorem checked4753 : row4753.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9554473/10000000), (9455661/5000000), (20997067/10000000)⟩],
    .empty⟩

theorem checked4754 : row4754.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2440347/2500000), (1863189/1000000), (2679081/1250000)⟩,
     ⟨(6474419/10000000), (207167/200000), (1647193/1250000)⟩],
    .empty⟩

theorem checked4755 : row4755.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9983141/10000000), (3670259/2000000), (4368681/2000000)⟩,
     ⟨(6505557/10000000), (1010839/1000000), (13122891/10000000)⟩],
    .empty⟩

theorem checked4756 : row4756.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1015201/1000000), (1801757/1000000), (22178753/10000000)⟩,
     ⟨(1629189/2500000), (4922131/5000000), (2603701/2000000)⟩],
    .empty⟩

theorem checked4757 : row4757.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1291089/1250000), (17682819/10000000), (4496919/2000000)⟩,
     ⟨(3256993/5000000), (9574227/10000000), (1287991/1000000)⟩],
    .empty⟩

theorem checked4758 : row4758.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(417673/400000), (8649949/5000000), (1134697/500000)⟩,
     ⟨(6431029/10000000), (9291753/10000000), (2503439/2000000)⟩],
    .empty⟩

theorem checked4759 : row4759.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed339 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4746, checked4746⟩
  | ⟨1, _⟩ => ⟨row4747, checked4747⟩
  | ⟨2, _⟩ => ⟨row4748, checked4748⟩
  | ⟨3, _⟩ => ⟨row4749, checked4749⟩
  | ⟨4, _⟩ => ⟨row4750, checked4750⟩
  | ⟨5, _⟩ => ⟨row4751, checked4751⟩
  | ⟨6, _⟩ => ⟨row4752, checked4752⟩
  | ⟨7, _⟩ => ⟨row4753, checked4753⟩
  | ⟨8, _⟩ => ⟨row4754, checked4754⟩
  | ⟨9, _⟩ => ⟨row4755, checked4755⟩
  | ⟨10, _⟩ => ⟨row4756, checked4756⟩
  | ⟨11, _⟩ => ⟨row4757, checked4757⟩
  | ⟨12, _⟩ => ⟨row4758, checked4758⟩
  | ⟨13, _⟩ => ⟨row4759, checked4759⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

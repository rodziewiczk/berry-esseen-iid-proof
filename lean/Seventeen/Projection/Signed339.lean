module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(296563/312500), (4162027/2000000), (8381833/5000000)⟩],
    .empty⟩

theorem checked4746 : row4746.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9635549/10000000), (5201093/2500000), (8658487/5000000)⟩],
    .empty⟩

theorem checked4747 : row4747.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9580597/10000000), (20377687/10000000), (8895461/5000000)⟩],
    .empty⟩

theorem checked4748 : row4748.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9525233/10000000), (3990307/2000000), (18214149/10000000)⟩],
    .empty⟩

theorem checked4749 : row4749.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1194133/1250000), (9869369/5000000), (18797993/10000000)⟩],
    .empty⟩

theorem checked4750 : row4750.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9555141/10000000), (784259/400000), (1215121/625000)⟩],
    .empty⟩

theorem checked4751 : row4751.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9748731/10000000), (19467993/10000000), (5016853/2500000)⟩],
    .empty⟩

theorem checked4752 : row4752.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5015517/5000000), (19272213/10000000), (206207/100000)⟩],
    .empty⟩

theorem checked4753 : row4753.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1287507/1250000), (4761769/2500000), (21127133/10000000)⟩,
     ⟨(3402147/5000000), (1072397/1000000), (13114277/10000000)⟩],
    .empty⟩

theorem checked4754 : row4754.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5259751/5000000), (18768323/10000000), (21561471/10000000)⟩,
     ⟨(3488123/5000000), (5240993/5000000), (6706001/5000000)⟩],
    .empty⟩

theorem checked4755 : row4755.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5378707/5000000), (1155643/625000), (1373303/625000)⟩,
     ⟨(7018427/10000000), (2046671/2000000), (6688407/5000000)⟩],
    .empty⟩

theorem checked4756 : row4756.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10936459/10000000), (18157267/10000000), (22307139/10000000)⟩,
     ⟨(219969/312500), (9969527/10000000), (6645881/5000000)⟩],
    .empty⟩

theorem checked4757 : row4757.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11125893/10000000), (8912307/5000000), (2261333/1000000)⟩,
     ⟨(3523029/5000000), (1939983/2000000), (6588201/5000000)⟩],
    .empty⟩

theorem checked4758 : row4758.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4759 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11245771/10000000), (8721193/5000000), (178296/78125)⟩,
     ⟨(865087/1250000), (4708501/5000000), (6359869/5000000)⟩],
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

end Sharp.Seventeen.Projection

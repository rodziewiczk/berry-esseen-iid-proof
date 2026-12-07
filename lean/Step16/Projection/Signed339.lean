module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10278499/10000000), (5236633/2500000), (211383/125000)⟩],
    .empty⟩

theorem checked4746 : row4746.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10441237/10000000), (20943817/10000000), (17466069/10000000)⟩],
    .empty⟩

theorem checked4747 : row4747.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5194153/5000000), (10259951/5000000), (17940561/10000000)⟩],
    .empty⟩

theorem checked4748 : row4748.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5167513/5000000), (314009/156250), (18364341/10000000)⟩],
    .empty⟩

theorem checked4749 : row4749.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(259251/250000), (9943383/5000000), (3789773/2000000)⟩],
    .empty⟩

theorem checked4750 : row4750.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5187963/5000000), (9878577/5000000), (19593119/10000000)⟩],
    .empty⟩

theorem checked4751 : row4751.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2116617/2000000), (784917/400000), (20220473/10000000)⟩],
    .empty⟩

theorem checked4752 : row4752.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5443087/5000000), (9714697/5000000), (10386821/5000000)⟩,
     ⟨(3589151/5000000), (2773453/2500000), (13037311/10000000)⟩],
    .empty⟩

theorem checked4753 : row4753.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11175117/10000000), (19206551/10000000), (10640019/5000000)⟩,
     ⟨(368959/500000), (169841/156250), (13387061/10000000)⟩],
    .empty⟩

theorem checked4754 : row4754.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1140871/1000000), (9464287/5000000), (21712933/10000000)⟩,
     ⟨(3787093/5000000), (5314561/5000000), (856513/625000)⟩],
    .empty⟩

theorem checked4755 : row4755.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2333071/2000000), (18653471/10000000), (22125007/10000000)⟩,
     ⟨(1908141/2500000), (10382351/10000000), (855871/625000)⟩],
    .empty⟩

theorem checked4756 : row4756.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5927941/5000000), (18321257/10000000), (2807259/1250000)⟩,
     ⟨(7667601/10000000), (5059589/5000000), (3408253/2500000)⟩],
    .empty⟩

theorem checked4757 : row4757.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1206003/1000000), (17990991/10000000), (22764641/10000000)⟩,
     ⟨(7675293/10000000), (76957/78125), (3378579/2500000)⟩,
     ⟨(7172363/10000000), (9199599/10000000), (12013017/10000000)⟩],
    .empty⟩

theorem checked4758 : row4758.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4759 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12187531/10000000), (17609557/10000000), (22972287/10000000)⟩,
     ⟨(7487741/10000000), (9557997/10000000), (1295719/1000000)⟩],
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

end Sharp.Step16.Projection

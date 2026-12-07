module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(790771/1000000), (20181631/10000000), (1808649/1000000)⟩],
    .empty⟩

theorem checked4718 : row4718.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7958831/10000000), (20009261/10000000), (743213/400000)⟩],
    .empty⟩

theorem checked4719 : row4719.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(78699/100000), (19513839/10000000), (18982317/10000000)⟩],
    .empty⟩

theorem checked4720 : row4720.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7849221/10000000), (9513803/5000000), (19341129/10000000)⟩],
    .empty⟩

theorem checked4721 : row4721.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8034559/10000000), (1850717/1000000), (9806481/5000000)⟩],
    .empty⟩

theorem checked4722 : row4722.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1640123/2000000), (8991111/5000000), (4955069/2500000)⟩],
    .empty⟩

theorem checked4723 : row4723.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8445067/10000000), (3529759/2000000), (2019241/1000000)⟩],
    .empty⟩

theorem checked4724 : row4724.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(866827/1000000), (348067/200000), (20666001/10000000)⟩],
    .empty⟩

theorem checked4725 : row4725.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8901881/10000000), (3430509/2000000), (21109259/10000000)⟩],
    .empty⟩

theorem checked4726 : row4726.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(454271/500000), (4211703/2500000), (10737273/5000000)⟩],
    .empty⟩

theorem checked4727 : row4727.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1849177/2000000), (16512823/10000000), (10892117/5000000)⟩],
    .empty⟩

theorem checked4728 : row4728.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2345399/2500000), (16152081/10000000), (22037571/10000000)⟩,
     ⟨(1074673/2000000), (8616469/10000000), (600559/500000)⟩],
    .empty⟩

theorem checked4729 : row4729.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9462197/10000000), (1967557/1250000), (173529/78125)⟩,
     ⟨(1339219/2500000), (8323797/10000000), (11831537/10000000)⟩],
    .empty⟩

theorem checked4730 : row4730.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4731 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9462323/10000000), (7658389/5000000), (2221959/1000000)⟩],
    .empty⟩

theorem checked4731 : row4731.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed337 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4718, checked4718⟩
  | ⟨1, _⟩ => ⟨row4719, checked4719⟩
  | ⟨2, _⟩ => ⟨row4720, checked4720⟩
  | ⟨3, _⟩ => ⟨row4721, checked4721⟩
  | ⟨4, _⟩ => ⟨row4722, checked4722⟩
  | ⟨5, _⟩ => ⟨row4723, checked4723⟩
  | ⟨6, _⟩ => ⟨row4724, checked4724⟩
  | ⟨7, _⟩ => ⟨row4725, checked4725⟩
  | ⟨8, _⟩ => ⟨row4726, checked4726⟩
  | ⟨9, _⟩ => ⟨row4727, checked4727⟩
  | ⟨10, _⟩ => ⟨row4728, checked4728⟩
  | ⟨11, _⟩ => ⟨row4729, checked4729⟩
  | ⟨12, _⟩ => ⟨row4730, checked4730⟩
  | ⟨13, _⟩ => ⟨row4731, checked4731⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

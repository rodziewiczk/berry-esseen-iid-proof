module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7296647/5000000), (17447893/10000000), (33400253/10000000)⟩],
    .empty⟩

theorem checked2730 : row2730.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14524181/10000000), (17224729/10000000), (33143021/10000000)⟩],
    .empty⟩

theorem checked2731 : row2731.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2893741/2000000), (16960987/10000000), (16446171/5000000)⟩],
    .empty⟩

theorem checked2732 : row2732.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14434881/10000000), (522583/312500), (32654103/10000000)⟩],
    .empty⟩

theorem checked2733 : row2733.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14368447/10000000), (1028771/625000), (2024303/625000)⟩],
    .empty⟩

theorem checked2734 : row2734.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14277741/10000000), (16183107/10000000), (32102923/10000000)⟩],
    .empty⟩

theorem checked2735 : row2735.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14201013/10000000), (15932629/10000000), (127297/40000)⟩],
    .empty⟩

theorem checked2736 : row2736.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14101541/10000000), (244807/156250), (6305263/2000000)⟩],
    .empty⟩

theorem checked2737 : row2737.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7007489/5000000), (15419039/10000000), (1952191/625000)⟩],
    .empty⟩

theorem checked2738 : row2738.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3480921/2500000), (7585727/5000000), (15468899/5000000)⟩],
    .empty⟩

theorem checked2739 : row2739.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13811337/10000000), (7455413/5000000), (15311433/5000000)⟩],
    .empty⟩

theorem checked2740 : row2740.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13710979/10000000), (14665547/10000000), (30314209/10000000)⟩],
    .empty⟩

theorem checked2741 : row2741.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6759721/5000000), (14408559/10000000), (29846123/10000000)⟩],
    .empty⟩

theorem checked2742 : row2742.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2645479/2000000), (1416587/1000000), (2915639/1000000)⟩],
    .empty⟩

theorem checked2743 : row2743.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed195 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2730, checked2730⟩
  | ⟨1, _⟩ => ⟨row2731, checked2731⟩
  | ⟨2, _⟩ => ⟨row2732, checked2732⟩
  | ⟨3, _⟩ => ⟨row2733, checked2733⟩
  | ⟨4, _⟩ => ⟨row2734, checked2734⟩
  | ⟨5, _⟩ => ⟨row2735, checked2735⟩
  | ⟨6, _⟩ => ⟨row2736, checked2736⟩
  | ⟨7, _⟩ => ⟨row2737, checked2737⟩
  | ⟨8, _⟩ => ⟨row2738, checked2738⟩
  | ⟨9, _⟩ => ⟨row2739, checked2739⟩
  | ⟨10, _⟩ => ⟨row2740, checked2740⟩
  | ⟨11, _⟩ => ⟨row2741, checked2741⟩
  | ⟨12, _⟩ => ⟨row2742, checked2742⟩
  | ⟨13, _⟩ => ⟨row2743, checked2743⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

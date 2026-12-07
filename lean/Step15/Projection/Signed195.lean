module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3941679/2500000), (17605431/10000000), (33530833/10000000)⟩],
    .empty⟩

theorem checked2730 : row2730.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15688929/10000000), (2172261/1250000), (33270213/10000000)⟩],
    .empty⟩

theorem checked2731 : row2731.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7813871/5000000), (855589/500000), (33017513/10000000)⟩],
    .empty⟩

theorem checked2732 : row2732.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1949001/1250000), (16872679/10000000), (32778783/10000000)⟩],
    .empty⟩

theorem checked2733 : row2733.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(124153/80000), (16607821/10000000), (32511581/10000000)⟩],
    .empty⟩

theorem checked2734 : row2734.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1541957/1000000), (16326209/10000000), (322233/100000)⟩],
    .empty⟩

theorem checked2735 : row2735.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15335721/10000000), (1004327/625000), (31942769/10000000)⟩],
    .empty⟩

theorem checked2736 : row2736.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(609071/400000), (7900669/5000000), (791063/250000)⟩],
    .empty⟩

theorem checked2737 : row2737.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3026489/2000000), (15550389/10000000), (31349483/10000000)⟩],
    .empty⟩

theorem checked2738 : row2738.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(939567/625000), (3825121/2500000), (6210097/2000000)⟩],
    .empty⟩

theorem checked2739 : row2739.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7455179/5000000), (15036953/10000000), (7683329/2500000)⟩],
    .empty⟩

theorem checked2740 : row2740.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14801321/10000000), (14789389/10000000), (7605747/2500000)⟩],
    .empty⟩

theorem checked2741 : row2741.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(912123/625000), (3632373/2500000), (7488239/2500000)⟩],
    .empty⟩

theorem checked2742 : row2742.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2856021/2000000), (14284551/10000000), (7315567/2500000)⟩],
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

end Sharp.Step15.Projection

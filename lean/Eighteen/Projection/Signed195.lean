module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12709473/10000000), (2149821/1250000), (33194091/10000000)⟩],
    .empty⟩

theorem checked2730 : row2730.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12661897/10000000), (53097/31250), (4118673/1250000)⟩],
    .empty⟩

theorem checked2731 : row2731.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12615161/10000000), (16731349/10000000), (3270187/1000000)⟩],
    .empty⟩

theorem checked2732 : row2732.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12584623/10000000), (16494213/10000000), (253628/78125)⟩],
    .empty⟩

theorem checked2733 : row2733.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6263813/5000000), (324707/200000), (1610087/500000)⟩],
    .empty⟩

theorem checked2734 : row2734.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12451227/10000000), (3992991/2500000), (6384007/2000000)⟩],
    .empty⟩

theorem checked2735 : row2735.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12385591/10000000), (3931309/2500000), (31644273/10000000)⟩],
    .empty⟩

theorem checked2736 : row2736.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6150467/5000000), (1933121/1250000), (31350063/10000000)⟩],
    .empty⟩

theorem checked2737 : row2737.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6113271/5000000), (15220043/10000000), (31061589/10000000)⟩],
    .empty⟩

theorem checked2738 : row2738.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(607397/500000), (1497611/1000000), (15383529/5000000)⟩],
    .empty⟩

theorem checked2739 : row2739.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12051893/10000000), (14720181/10000000), (1522787/500000)⟩],
    .empty⟩

theorem checked2740 : row2740.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11965227/10000000), (14478493/10000000), (301497/100000)⟩],
    .empty⟩

theorem checked2741 : row2741.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11799023/10000000), (14226211/10000000), (29684791/10000000)⟩],
    .empty⟩

theorem checked2742 : row2742.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2308491/2000000), (874191/625000), (1812287/625000)⟩],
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

end Sharp.Eighteen.Projection

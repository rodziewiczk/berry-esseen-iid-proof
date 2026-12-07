module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3567953/5000000), (17972009/10000000), (20667203/10000000)⟩],
    .empty⟩

theorem checked2856 : row2856.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(721449/1000000), (4405153/2500000), (10378049/5000000)⟩],
    .empty⟩

theorem checked2857 : row2857.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3641419/5000000), (1718231/1000000), (4161969/2000000)⟩],
    .empty⟩

theorem checked2858 : row2858.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3670141/5000000), (3348249/2000000), (416591/200000)⟩],
    .empty⟩

theorem checked2859 : row2859.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7386289/10000000), (16297967/10000000), (1040817/500000)⟩],
    .empty⟩

theorem checked2860 : row2860.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3696247/5000000), (15823363/10000000), (20745051/10000000)⟩],
    .empty⟩

theorem checked2861 : row2861.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7414529/10000000), (15377301/10000000), (161482/78125)⟩],
    .empty⟩

theorem checked2862 : row2862.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(73979/100000), (745131/500000), (20540427/10000000)⟩],
    .empty⟩

theorem checked2863 : row2863.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(184881/250000), (903497/625000), (2040737/1000000)⟩],
    .empty⟩

theorem checked2864 : row2864.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7344239/10000000), (13983087/10000000), (2021411/1000000)⟩],
    .empty⟩

theorem checked2865 : row2865.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7293011/10000000), (13529363/10000000), (20005941/10000000)⟩],
    .empty⟩

theorem checked2866 : row2866.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7230031/10000000), (13081833/10000000), (19773233/10000000)⟩],
    .empty⟩

theorem checked2867 : row2867.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(450649/625000), (795933/625000), (19672271/10000000)⟩],
    .empty⟩

theorem checked2868 : row2868.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(284483/400000), (12455369/10000000), (3884067/2000000)⟩],
    .empty⟩

theorem checked2869 : row2869.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed204 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2856, checked2856⟩
  | ⟨1, _⟩ => ⟨row2857, checked2857⟩
  | ⟨2, _⟩ => ⟨row2858, checked2858⟩
  | ⟨3, _⟩ => ⟨row2859, checked2859⟩
  | ⟨4, _⟩ => ⟨row2860, checked2860⟩
  | ⟨5, _⟩ => ⟨row2861, checked2861⟩
  | ⟨6, _⟩ => ⟨row2862, checked2862⟩
  | ⟨7, _⟩ => ⟨row2863, checked2863⟩
  | ⟨8, _⟩ => ⟨row2864, checked2864⟩
  | ⟨9, _⟩ => ⟨row2865, checked2865⟩
  | ⟨10, _⟩ => ⟨row2866, checked2866⟩
  | ⟨11, _⟩ => ⟨row2867, checked2867⟩
  | ⟨12, _⟩ => ⟨row2868, checked2868⟩
  | ⟨13, _⟩ => ⟨row2869, checked2869⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

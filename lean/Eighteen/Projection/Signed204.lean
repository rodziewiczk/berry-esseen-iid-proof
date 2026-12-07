module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1656471/2500000), (892201/500000), (10273111/5000000)⟩],
    .empty⟩

theorem checked2856 : row2856.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6699989/10000000), (8746597/5000000), (20636857/10000000)⟩],
    .empty⟩

theorem checked2857 : row2857.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6764431/10000000), (17055231/10000000), (5173059/2500000)⟩],
    .empty⟩

theorem checked2858 : row2858.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3409291/5000000), (4153621/2500000), (4142693/2000000)⟩],
    .empty⟩

theorem checked2859 : row2859.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6861943/10000000), (16171509/10000000), (10350839/5000000)⟩],
    .empty⟩

theorem checked2860 : row2860.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6869559/10000000), (15698969/10000000), (4126667/2000000)⟩],
    .empty⟩

theorem checked2861 : row2861.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861289/1250000), (3813297/2500000), (2055919/1000000)⟩],
    .empty⟩

theorem checked2862 : row2862.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3438041/5000000), (2956043/2000000), (10216169/5000000)⟩],
    .empty⟩

theorem checked2863 : row2863.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1718389/2500000), (14333827/10000000), (203003/100000)⟩],
    .empty⟩

theorem checked2864 : row2864.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1708061/2500000), (13873001/10000000), (20114403/10000000)⟩],
    .empty⟩

theorem checked2865 : row2865.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3392653/5000000), (13420919/10000000), (622133/312500)⟩],
    .empty⟩

theorem checked2866 : row2866.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6726749/10000000), (12974451/10000000), (9838477/5000000)⟩],
    .empty⟩

theorem checked2867 : row2867.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(419401/625000), (98672/78125), (19578527/10000000)⟩],
    .empty⟩

theorem checked2868 : row2868.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264757/400000), (3087891/2500000), (4831813/2500000)⟩],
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

end Sharp.Eighteen.Projection

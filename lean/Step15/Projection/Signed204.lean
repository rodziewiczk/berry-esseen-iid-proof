module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(845169/1000000), (9155689/5000000), (10496927/5000000)⟩],
    .empty⟩

theorem checked2856 : row2856.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8545929/10000000), (8975921/5000000), (2109041/1000000)⟩],
    .empty⟩

theorem checked2857 : row2857.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2157261/2500000), (437821/250000), (21152651/10000000)⟩],
    .empty⟩

theorem checked2858 : row2858.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(870023/1000000), (17071151/10000000), (2118163/1000000)⟩],
    .empty⟩

theorem checked2859 : row2859.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8758837/10000000), (16627317/10000000), (10589213/5000000)⟩],
    .empty⟩

theorem checked2860 : row2860.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(175183/200000), (16140643/10000000), (5276861/2500000)⟩],
    .empty⟩

theorem checked2861 : row2861.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1758241/2000000), (15694139/10000000), (841741/400000)⟩],
    .empty⟩

theorem checked2862 : row2862.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8809539/10000000), (3049419/2000000), (10475339/5000000)⟩],
    .empty⟩

theorem checked2863 : row2863.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(878191/1000000), (2954137/2000000), (4160913/2000000)⟩],
    .empty⟩

theorem checked2864 : row2864.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4359119/5000000), (1784359/1250000), (20614513/10000000)⟩],
    .empty⟩

theorem checked2865 : row2865.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8694979/10000000), (13845423/10000000), (20441787/10000000)⟩,
     ⟨(1043861/2000000), (8074261/10000000), (471337/400000)⟩],
    .empty⟩

theorem checked2866 : row2866.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4313333/5000000), (13394007/10000000), (20219937/10000000)⟩,
     ⟨(5163193/10000000), (7796181/10000000), (5807067/5000000)⟩],
    .empty⟩

theorem checked2867 : row2867.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2868 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8628449/10000000), (326537/250000), (1007383/500000)⟩],
    .empty⟩

theorem checked2868 : row2868.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2869 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8502119/10000000), (12760511/10000000), (3980859/2000000)⟩],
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

end Sharp.Step15.Projection

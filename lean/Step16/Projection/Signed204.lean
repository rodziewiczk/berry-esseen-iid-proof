module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7734757/10000000), (18123593/10000000), (10405303/5000000)⟩],
    .empty⟩

theorem checked2856 : row2856.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7818399/10000000), (3554303/2000000), (5224363/2500000)⟩],
    .empty⟩

theorem checked2857 : row2857.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197279/250000), (3466561/2000000), (20949281/10000000)⟩],
    .empty⟩

theorem checked2858 : row2858.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(318093/400000), (4222839/2500000), (20967193/10000000)⟩],
    .empty⟩

theorem checked2859 : row2859.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8001323/10000000), (16447713/10000000), (20952313/10000000)⟩],
    .empty⟩

theorem checked2860 : row2860.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4002313/5000000), (1596977/1000000), (5219187/2500000)⟩],
    .empty⟩

theorem checked2861 : row2861.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8028111/10000000), (15523371/10000000), (1039999/500000)⟩],
    .empty⟩

theorem checked2862 : row2862.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8009447/10000000), (940479/625000), (20668733/10000000)⟩],
    .empty⟩

theorem checked2863 : row2863.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8006639/10000000), (14600663/10000000), (20534481/10000000)⟩],
    .empty⟩

theorem checked2864 : row2864.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(248249/312500), (7057209/5000000), (5083299/2500000)⟩],
    .empty⟩

theorem checked2865 : row2865.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7887619/10000000), (2731759/2000000), (2012267/1000000)⟩],
    .empty⟩

theorem checked2866 : row2866.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3909387/5000000), (13209357/10000000), (4971931/2500000)⟩],
    .empty⟩

theorem checked2867 : row2867.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2868 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3897841/5000000), (2572063/2000000), (494611/250000)⟩],
    .empty⟩

theorem checked2868 : row2868.check Seed.band06.val.rho (Seed.band06.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2869 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7689423/10000000), (314487/250000), (3906349/2000000)⟩],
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

end Sharp.Step16.Projection

module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(646271/1000000), (17746591/10000000), (19238903/10000000)⟩],
    .empty⟩

theorem checked2870 : row2870.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3272837/5000000), (8711057/5000000), (605473/312500)⟩],
    .empty⟩

theorem checked2871 : row2871.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3309823/5000000), (4246681/2500000), (973759/500000)⟩],
    .empty⟩

theorem checked2872 : row2872.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6683767/10000000), (16547637/10000000), (4885001/2500000)⟩],
    .empty⟩

theorem checked2873 : row2873.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(421083/625000), (16105439/10000000), (4892659/2500000)⟩],
    .empty⟩

theorem checked2874 : row2874.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1355953/2000000), (7830357/5000000), (19568143/10000000)⟩],
    .empty⟩

theorem checked2875 : row2875.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1362129/2000000), (304281/200000), (9766809/5000000)⟩],
    .empty⟩

theorem checked2876 : row2876.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6829659/10000000), (922877/625000), (19468167/10000000)⟩],
    .empty⟩

theorem checked2877 : row2877.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1362051/2000000), (357217/250000), (9673953/5000000)⟩],
    .empty⟩

theorem checked2878 : row2878.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3402527/5000000), (6923653/5000000), (19224109/10000000)⟩],
    .empty⟩

theorem checked2879 : row2879.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(677141/1000000), (6703487/5000000), (19058131/10000000)⟩],
    .empty⟩

theorem checked2880 : row2880.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3401239/5000000), (524869/400000), (19114531/10000000)⟩],
    .empty⟩

theorem checked2881 : row2881.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1706767/2500000), (12844559/10000000), (3835327/2000000)⟩],
    .empty⟩

theorem checked2882 : row2882.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3366649/5000000), (12539109/10000000), (18959051/10000000)⟩],
    .empty⟩

theorem checked2883 : row2883.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed205 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2870, checked2870⟩
  | ⟨1, _⟩ => ⟨row2871, checked2871⟩
  | ⟨2, _⟩ => ⟨row2872, checked2872⟩
  | ⟨3, _⟩ => ⟨row2873, checked2873⟩
  | ⟨4, _⟩ => ⟨row2874, checked2874⟩
  | ⟨5, _⟩ => ⟨row2875, checked2875⟩
  | ⟨6, _⟩ => ⟨row2876, checked2876⟩
  | ⟨7, _⟩ => ⟨row2877, checked2877⟩
  | ⟨8, _⟩ => ⟨row2878, checked2878⟩
  | ⟨9, _⟩ => ⟨row2879, checked2879⟩
  | ⟨10, _⟩ => ⟨row2880, checked2880⟩
  | ⟨11, _⟩ => ⟨row2881, checked2881⟩
  | ⟨12, _⟩ => ⟨row2882, checked2882⟩
  | ⟨13, _⟩ => ⟨row2883, checked2883⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3509263/5000000), (8951859/5000000), (4848977/2500000)⟩],
    .empty⟩

theorem checked2870 : row2870.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1777763/2500000), (17571801/10000000), (4885493/2500000)⟩],
    .empty⟩

theorem checked2871 : row2871.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(719449/1000000), (17136307/10000000), (982627/500000)⟩],
    .empty⟩

theorem checked2872 : row2872.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(912623/1250000), (4182567/2500000), (1975921/1000000)⟩],
    .empty⟩

theorem checked2873 : row2873.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3681777/5000000), (16288079/10000000), (9900611/5000000)⟩],
    .empty⟩

theorem checked2874 : row2874.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7381559/10000000), (3952577/2500000), (19780769/10000000)⟩],
    .empty⟩

theorem checked2875 : row2875.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1855171/2500000), (15363739/10000000), (493977/250000)⟩],
    .empty⟩

theorem checked2876 : row2876.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(372373/500000), (932241/625000), (3941387/2000000)⟩],
    .empty⟩

theorem checked2877 : row2877.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7461631/10000000), (3616811/2500000), (3925081/2000000)⟩],
    .empty⟩

theorem checked2878 : row2878.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(929251/1250000), (3497817/2500000), (19490179/10000000)⟩],
    .empty⟩

theorem checked2879 : row2879.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7396963/10000000), (6771571/5000000), (9665827/5000000)⟩],
    .empty⟩

theorem checked2880 : row2880.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3731827/5000000), (207557/156250), (19427797/10000000)⟩],
    .empty⟩

theorem checked2881 : row2881.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2882 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1874061/2500000), (203211/156250), (9753481/5000000)⟩],
    .empty⟩

theorem checked2882 : row2882.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2883 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7422709/10000000), (12717503/10000000), (9665373/5000000)⟩],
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

end Sharp.Step16.Projection

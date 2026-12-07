module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(299653/500000), (220239/125000), (4778897/2500000)⟩],
    .empty⟩

theorem checked2870 : row2870.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6071327/10000000), (691809/400000), (19253713/10000000)⟩],
    .empty⟩

theorem checked2871 : row2871.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1228221/2000000), (8430047/5000000), (9677767/5000000)⟩],
    .empty⟩

theorem checked2872 : row2872.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(387599/625000), (8210619/5000000), (9711011/5000000)⟩],
    .empty⟩

theorem checked2873 : row2873.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6252099/10000000), (15979249/10000000), (9727103/5000000)⟩],
    .empty⟩

theorem checked2874 : row2874.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6292121/10000000), (3106943/2000000), (9726579/5000000)⟩],
    .empty⟩

theorem checked2875 : row2875.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1264249/2000000), (7544113/5000000), (19419971/10000000)⟩],
    .empty⟩

theorem checked2876 : row2876.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6339179/10000000), (117123/80000), (3871151/2000000)⟩],
    .empty⟩

theorem checked2877 : row2877.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1580591/2500000), (708231/500000), (3847589/2000000)⟩],
    .empty⟩

theorem checked2878 : row2878.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6317473/10000000), (6864039/5000000), (2389397/1250000)⟩],
    .empty⟩

theorem checked2879 : row2879.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(629247/1000000), (13295339/10000000), (296199/156250)⟩],
    .empty⟩

theorem checked2880 : row2880.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6322991/10000000), (13011201/10000000), (19014783/10000000)⟩],
    .empty⟩

theorem checked2881 : row2881.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6346877/10000000), (254689/200000), (238473/125000)⟩],
    .empty⟩

theorem checked2882 : row2882.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6260723/10000000), (12431071/10000000), (4715497/2500000)⟩],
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

end Sharp.Eighteen.Projection

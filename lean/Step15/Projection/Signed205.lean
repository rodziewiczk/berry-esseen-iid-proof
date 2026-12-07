module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7671513/10000000), (723097/400000), (9782073/5000000)⟩],
    .empty⟩

theorem checked2870 : row2870.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row2871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3885177/5000000), (8872361/5000000), (3941527/2000000)⟩],
    .empty⟩

theorem checked2871 : row2871.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row2872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7859499/10000000), (17308841/10000000), (19815779/10000000)⟩],
    .empty⟩

theorem checked2872 : row2872.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row2873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7983133/10000000), (3382229/2000000), (19928303/10000000)⟩],
    .empty⟩

theorem checked2873 : row2873.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row2874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8049997/10000000), (1646863/1000000), (9984043/5000000)⟩],
    .empty⟩

theorem checked2874 : row2874.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row2875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8059399/10000000), (15981879/10000000), (19937613/10000000)⟩],
    .empty⟩

theorem checked2875 : row2875.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row2876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8101211/10000000), (3883759/2500000), (4978519/2500000)⟩],
    .empty⟩

theorem checked2876 : row2876.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row2877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4064911/5000000), (1508689/1000000), (9930109/5000000)⟩],
    .empty⟩

theorem checked2877 : row2877.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row2878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8144957/10000000), (7319011/5000000), (9888553/5000000)⟩],
    .empty⟩

theorem checked2878 : row2878.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row2879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2028589/2500000), (14159121/10000000), (19639811/10000000)⟩],
    .empty⟩

theorem checked2879 : row2879.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row2880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8070531/10000000), (13703051/10000000), (19476787/10000000)⟩,
     ⟨(4704169/10000000), (7757461/10000000), (5535379/5000000)⟩],
    .empty⟩

theorem checked2880 : row2880.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row2881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8142043/10000000), (2688769/2000000), (19572267/10000000)⟩,
     ⟨(4727089/10000000), (1890339/2500000), (2756043/2500000)⟩],
    .empty⟩

theorem checked2881 : row2881.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row2882 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8174763/10000000), (263287/200000), (19649339/10000000)⟩],
    .empty⟩

theorem checked2882 : row2882.check Seed.band06.val.rho (Seed.band06.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row2883 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8094049/10000000), (6437477/5000000), (19471971/10000000)⟩],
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

end Sharp.Step15.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1447809/2500000), (17955959/10000000), (287263/200000)⟩],
    .empty⟩

theorem checked2940 : row2940.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1453421/2500000), (1115237/625000), (917031/625000)⟩],
    .empty⟩

theorem checked2941 : row2941.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(718133/1250000), (8738233/5000000), (46671/31250)⟩],
    .empty⟩

theorem checked2942 : row2942.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5673569/10000000), (1710487/1000000), (3791631/2500000)⟩],
    .empty⟩

theorem checked2943 : row2943.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5644651/10000000), (8404891/5000000), (3087917/2000000)⟩],
    .empty⟩

theorem checked2944 : row2944.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(280863/500000), (1665449/1000000), (7913527/5000000)⟩],
    .empty⟩

theorem checked2945 : row2945.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5608713/10000000), (1650771/1000000), (3243093/2000000)⟩],
    .empty⟩

theorem checked2946 : row2946.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2807329/5000000), (3264009/2000000), (4138329/2500000)⟩],
    .empty⟩

theorem checked2947 : row2947.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1149573/2000000), (2017893/1250000), (337821/200000)⟩],
    .empty⟩

theorem checked2948 : row2948.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2925191/5000000), (15924891/10000000), (4294023/2500000)⟩],
    .empty⟩

theorem checked2949 : row2949.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2972999/5000000), (15692051/10000000), (17433929/10000000)⟩,
     ⟨(1880341/5000000), (64777/78125), (9966159/10000000)⟩],
    .empty⟩

theorem checked2950 : row2950.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6034019/10000000), (15445183/10000000), (17664061/10000000)⟩,
     ⟨(1891881/5000000), (8104283/10000000), (4971069/5000000)⟩],
    .empty⟩

theorem checked2951 : row2951.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6113837/10000000), (3036979/2000000), (8933039/5000000)⟩,
     ⟨(3801813/10000000), (3956797/5000000), (9898847/10000000)⟩],
    .empty⟩

theorem checked2952 : row2952.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2953 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(306511/500000), (14884871/10000000), (1120169/625000)⟩],
    .empty⟩

theorem checked2953 : row2953.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed210 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2940, checked2940⟩
  | ⟨1, _⟩ => ⟨row2941, checked2941⟩
  | ⟨2, _⟩ => ⟨row2942, checked2942⟩
  | ⟨3, _⟩ => ⟨row2943, checked2943⟩
  | ⟨4, _⟩ => ⟨row2944, checked2944⟩
  | ⟨5, _⟩ => ⟨row2945, checked2945⟩
  | ⟨6, _⟩ => ⟨row2946, checked2946⟩
  | ⟨7, _⟩ => ⟨row2947, checked2947⟩
  | ⟨8, _⟩ => ⟨row2948, checked2948⟩
  | ⟨9, _⟩ => ⟨row2949, checked2949⟩
  | ⟨10, _⟩ => ⟨row2950, checked2950⟩
  | ⟨11, _⟩ => ⟨row2951, checked2951⟩
  | ⟨12, _⟩ => ⟨row2952, checked2952⟩
  | ⟨13, _⟩ => ⟨row2953, checked2953⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

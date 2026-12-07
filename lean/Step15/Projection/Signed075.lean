module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5011051/10000000), (7360189/5000000), (2003999/1250000)⟩],
    .empty⟩

theorem checked1050 : row1050.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2515393/5000000), (14576079/10000000), (16073741/10000000)⟩],
    .empty⟩

theorem checked1051 : row1051.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5048689/10000000), (897021/625000), (8053599/5000000)⟩],
    .empty⟩

theorem checked1052 : row1052.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(158271/312500), (14128367/10000000), (8066227/5000000)⟩],
    .empty⟩

theorem checked1053 : row1053.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2526457/5000000), (13873101/10000000), (16120321/10000000)⟩],
    .empty⟩

theorem checked1054 : row1054.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(316551/625000), (2729771/2000000), (2016203/1250000)⟩],
    .empty⟩

theorem checked1055 : row1055.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2537289/5000000), (13424603/10000000), (645241/400000)⟩],
    .empty⟩

theorem checked1056 : row1056.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5082143/10000000), (13200419/10000000), (16124631/10000000)⟩],
    .empty⟩

theorem checked1057 : row1057.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5087461/10000000), (6488189/5000000), (8055279/5000000)⟩,
     ⟨(3316127/10000000), (1845563/2500000), (2369077/2500000)⟩],
    .empty⟩

theorem checked1058 : row1058.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1272623/2500000), (3188139/2500000), (8044459/5000000)⟩,
     ⟨(826169/2500000), (7249787/10000000), (1889351/2000000)⟩],
    .empty⟩

theorem checked1059 : row1059.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1263787/2500000), (12484817/10000000), (640791/400000)⟩,
     ⟨(3290689/10000000), (3556803/5000000), (1175681/1250000)⟩],
    .empty⟩

theorem checked1060 : row1060.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1263377/2500000), (12262691/10000000), (7991751/5000000)⟩,
     ⟨(3276907/10000000), (3490323/5000000), (936699/1000000)⟩],
    .empty⟩

theorem checked1061 : row1061.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5049499/10000000), (6024561/5000000), (3985003/2500000)⟩,
     ⟨(3261943/10000000), (1711887/2500000), (4662043/5000000)⟩],
    .empty⟩

theorem checked1062 : row1062.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1063 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1245133/2500000), (5902999/5000000), (7868519/5000000)⟩],
    .empty⟩

theorem checked1063 : row1063.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed075 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1050, checked1050⟩
  | ⟨1, _⟩ => ⟨row1051, checked1051⟩
  | ⟨2, _⟩ => ⟨row1052, checked1052⟩
  | ⟨3, _⟩ => ⟨row1053, checked1053⟩
  | ⟨4, _⟩ => ⟨row1054, checked1054⟩
  | ⟨5, _⟩ => ⟨row1055, checked1055⟩
  | ⟨6, _⟩ => ⟨row1056, checked1056⟩
  | ⟨7, _⟩ => ⟨row1057, checked1057⟩
  | ⟨8, _⟩ => ⟨row1058, checked1058⟩
  | ⟨9, _⟩ => ⟨row1059, checked1059⟩
  | ⟨10, _⟩ => ⟨row1060, checked1060⟩
  | ⟨11, _⟩ => ⟨row1061, checked1061⟩
  | ⟨12, _⟩ => ⟨row1062, checked1062⟩
  | ⟨13, _⟩ => ⟨row1063, checked1063⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

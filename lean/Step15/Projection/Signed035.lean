module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(821787/1250000), (685531/500000), (9942539/5000000)⟩],
    .empty⟩

theorem checked490 : row490.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1644217/2500000), (6846273/5000000), (19869393/10000000)⟩],
    .empty⟩

theorem checked491 : row491.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(409681/625000), (13609861/10000000), (2478337/1250000)⟩],
    .empty⟩

theorem checked492 : row492.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6556613/10000000), (13522883/10000000), (9904223/5000000)⟩],
    .empty⟩

theorem checked493 : row493.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(65579/100000), (6718011/5000000), (9894453/5000000)⟩],
    .empty⟩

theorem checked494 : row494.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1639689/2500000), (13349281/10000000), (9884043/5000000)⟩,
     ⟨(4782029/10000000), (4309139/5000000), (12054267/10000000)⟩],
    .empty⟩

theorem checked495 : row495.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(327959/500000), (1657833/1250000), (3949199/2000000)⟩,
     ⟨(2392771/5000000), (4284777/5000000), (12071487/10000000)⟩],
    .empty⟩

theorem checked496 : row496.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6559171/10000000), (527047/400000), (19722643/10000000)⟩,
     ⟨(4788961/10000000), (8518107/10000000), (2417613/2000000)⟩],
    .empty⟩

theorem checked497 : row497.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(819841/1250000), (13089819/10000000), (19698041/10000000)⟩,
     ⟨(1196599/2500000), (4233307/5000000), (12077839/10000000)⟩],
    .empty⟩

theorem checked498 : row498.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6526677/10000000), (1620751/1250000), (4909821/2500000)⟩,
     ⟨(4780197/10000000), (4205417/5000000), (753383/625000)⟩],
    .empty⟩

theorem checked499 : row499.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1305073/2000000), (6439973/5000000), (980613/500000)⟩,
     ⟨(955269/2000000), (2089821/2500000), (12038493/10000000)⟩],
    .empty⟩

theorem checked500 : row500.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6523617/10000000), (799763/625000), (3916803/2000000)⟩,
     ⟨(1193071/2500000), (8307703/10000000), (37569/31250)⟩],
    .empty⟩

theorem checked501 : row501.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(406343/625000), (1271407/1000000), (4872543/2500000)⟩,
     ⟨(4756977/10000000), (8252637/10000000), (747399/625000)⟩],
    .empty⟩

theorem checked502 : row502.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3234399/5000000), (12632051/10000000), (19362219/10000000)⟩,
     ⟨(295793/625000), (409627/500000), (5933321/5000000)⟩],
    .empty⟩

theorem checked503 : row503.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed035 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row490, checked490⟩
  | ⟨1, _⟩ => ⟨row491, checked491⟩
  | ⟨2, _⟩ => ⟨row492, checked492⟩
  | ⟨3, _⟩ => ⟨row493, checked493⟩
  | ⟨4, _⟩ => ⟨row494, checked494⟩
  | ⟨5, _⟩ => ⟨row495, checked495⟩
  | ⟨6, _⟩ => ⟨row496, checked496⟩
  | ⟨7, _⟩ => ⟨row497, checked497⟩
  | ⟨8, _⟩ => ⟨row498, checked498⟩
  | ⟨9, _⟩ => ⟨row499, checked499⟩
  | ⟨10, _⟩ => ⟨row500, checked500⟩
  | ⟨11, _⟩ => ⟨row501, checked501⟩
  | ⟨12, _⟩ => ⟨row502, checked502⟩
  | ⟨13, _⟩ => ⟨row503, checked503⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

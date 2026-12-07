module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1241621/625000), (4663551/2500000), (8252981/2000000)⟩],
    .empty⟩

theorem checked4060 : row4060.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9861133/5000000), (9195949/5000000), (1633063/400000)⟩],
    .empty⟩

theorem checked4061 : row4061.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19601551/10000000), (724463/400000), (8080313/2000000)⟩],
    .empty⟩

theorem checked4062 : row4062.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19475961/10000000), (17841371/10000000), (39972039/10000000)⟩],
    .empty⟩

theorem checked4063 : row4063.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19343411/10000000), (4393473/2500000), (9884191/2500000)⟩],
    .empty⟩

theorem checked4064 : row4064.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19202049/10000000), (17305211/10000000), (7818931/2000000)⟩],
    .empty⟩

theorem checked4065 : row4065.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4764063/2500000), (8519361/5000000), (19324299/5000000)⟩],
    .empty⟩

theorem checked4066 : row4066.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(150993/80000), (4187327/2500000), (38178341/10000000)⟩],
    .empty⟩

theorem checked4067 : row4067.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18716247/10000000), (4121127/2500000), (37722579/10000000)⟩],
    .empty⟩

theorem checked4068 : row4068.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18523397/10000000), (4049461/2500000), (37243619/10000000)⟩],
    .empty⟩

theorem checked4069 : row4069.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9176441/5000000), (124484/78125), (3677803/1000000)⟩],
    .empty⟩

theorem checked4070 : row4070.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9089299/5000000), (3134461/2000000), (18154611/5000000)⟩],
    .empty⟩

theorem checked4071 : row4071.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8882451/5000000), (15390299/10000000), (17730559/5000000)⟩],
    .empty⟩

theorem checked4072 : row4072.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8651721/5000000), (15131329/10000000), (8623357/2500000)⟩],
    .empty⟩

theorem checked4073 : row4073.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed290 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4060, checked4060⟩
  | ⟨1, _⟩ => ⟨row4061, checked4061⟩
  | ⟨2, _⟩ => ⟨row4062, checked4062⟩
  | ⟨3, _⟩ => ⟨row4063, checked4063⟩
  | ⟨4, _⟩ => ⟨row4064, checked4064⟩
  | ⟨5, _⟩ => ⟨row4065, checked4065⟩
  | ⟨6, _⟩ => ⟨row4066, checked4066⟩
  | ⟨7, _⟩ => ⟨row4067, checked4067⟩
  | ⟨8, _⟩ => ⟨row4068, checked4068⟩
  | ⟨9, _⟩ => ⟨row4069, checked4069⟩
  | ⟨10, _⟩ => ⟨row4070, checked4070⟩
  | ⟨11, _⟩ => ⟨row4071, checked4071⟩
  | ⟨12, _⟩ => ⟨row4072, checked4072⟩
  | ⟨13, _⟩ => ⟨row4073, checked4073⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

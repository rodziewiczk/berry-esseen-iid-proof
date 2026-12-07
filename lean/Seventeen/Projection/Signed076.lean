module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3862499/10000000), (894213/625000), (1483609/1000000)⟩],
    .empty⟩

theorem checked1064 : row1064.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3879919/10000000), (14167997/10000000), (14890869/10000000)⟩],
    .empty⟩

theorem checked1065 : row1065.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3895803/10000000), (13941861/10000000), (1867099/1250000)⟩],
    .empty⟩

theorem checked1066 : row1066.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(488757/1250000), (2743041/2000000), (14973941/10000000)⟩],
    .empty⟩

theorem checked1067 : row1067.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3922591/10000000), (13488111/10000000), (15002403/10000000)⟩],
    .empty⟩

theorem checked1068 : row1068.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393333/1000000), (1657583/1250000), (3755569/2500000)⟩],
    .empty⟩

theorem checked1069 : row1069.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(788441/2000000), (13032949/10000000), (15033661/10000000)⟩],
    .empty⟩

theorem checked1070 : row1070.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(987289/2500000), (256101/200000), (7518333/5000000)⟩],
    .empty⟩

theorem checked1071 : row1071.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3954129/10000000), (393033/312500), (7515701/5000000)⟩],
    .empty⟩

theorem checked1072 : row1072.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98927/250000), (3087263/2500000), (7508993/5000000)⟩],
    .empty⟩

theorem checked1073 : row1073.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(196539/500000), (12082289/10000000), (7480161/5000000)⟩],
    .empty⟩

theorem checked1074 : row1074.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3929581/10000000), (5932061/5000000), (14931093/10000000)⟩],
    .empty⟩

theorem checked1075 : row1075.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(981567/2500000), (5823037/5000000), (3723517/2500000)⟩],
    .empty⟩

theorem checked1076 : row1076.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1077 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(121003/312500), (1425287/1250000), (7353457/5000000)⟩],
    .empty⟩

theorem checked1077 : row1077.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed076 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1064, checked1064⟩
  | ⟨1, _⟩ => ⟨row1065, checked1065⟩
  | ⟨2, _⟩ => ⟨row1066, checked1066⟩
  | ⟨3, _⟩ => ⟨row1067, checked1067⟩
  | ⟨4, _⟩ => ⟨row1068, checked1068⟩
  | ⟨5, _⟩ => ⟨row1069, checked1069⟩
  | ⟨6, _⟩ => ⟨row1070, checked1070⟩
  | ⟨7, _⟩ => ⟨row1071, checked1071⟩
  | ⟨8, _⟩ => ⟨row1072, checked1072⟩
  | ⟨9, _⟩ => ⟨row1073, checked1073⟩
  | ⟨10, _⟩ => ⟨row1074, checked1074⟩
  | ⟨11, _⟩ => ⟨row1075, checked1075⟩
  | ⟨12, _⟩ => ⟨row1076, checked1076⟩
  | ⟨13, _⟩ => ⟨row1077, checked1077⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

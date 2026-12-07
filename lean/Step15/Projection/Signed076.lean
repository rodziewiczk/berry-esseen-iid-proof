module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(574151/1250000), (14577957/10000000), (15103129/10000000)⟩],
    .empty⟩

theorem checked1064 : row1064.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2306479/5000000), (14438013/10000000), (15156059/10000000)⟩],
    .empty⟩

theorem checked1065 : row1065.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4630963/10000000), (14211923/10000000), (15200193/10000000)⟩],
    .empty⟩

theorem checked1066 : row1066.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(929423/2000000), (559413/400000), (15235613/10000000)⟩],
    .empty⟩

theorem checked1067 : row1067.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4661313/10000000), (13758301/10000000), (1526241/1000000)⟩],
    .empty⟩

theorem checked1068 : row1068.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(467347/1000000), (13530933/10000000), (15280679/10000000)⟩],
    .empty⟩

theorem checked1069 : row1069.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4683507/10000000), (2660661/2000000), (15290523/10000000)⟩],
    .empty⟩

theorem checked1070 : row1070.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4691353/10000000), (13075499/10000000), (305841/200000)⟩],
    .empty⟩

theorem checked1071 : row1071.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(93939/200000), (12847601/10000000), (3821343/2500000)⟩,
     ⟨(2995639/10000000), (7118379/10000000), (8913553/10000000)⟩],
    .empty⟩

theorem checked1072 : row1072.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(940049/2000000), (2523939/2000000), (3054121/2000000)⟩,
     ⟨(373021/1250000), (3491733/5000000), (8887371/10000000)⟩],
    .empty⟩

theorem checked1073 : row1073.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4665141/10000000), (12346821/10000000), (1900811/1250000)⟩,
     ⟨(594067/2000000), (684489/1000000), (8849681/10000000)⟩],
    .empty⟩

theorem checked1074 : row1074.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4663711/10000000), (2423811/2000000), (15176053/10000000)⟩,
     ⟨(2956569/10000000), (6710753/10000000), (8814267/10000000)⟩],
    .empty⟩

theorem checked1075 : row1075.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4659873/10000000), (5950089/5000000), (3784471/2500000)⟩,
     ⟨(2941633/10000000), (822043/1250000), (2193559/2500000)⟩],
    .empty⟩

theorem checked1076 : row1076.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1077 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4594861/10000000), (11653049/10000000), (14947231/10000000)⟩],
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

end Sharp.Step15.Projection

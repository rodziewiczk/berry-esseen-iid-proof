module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(358207/1000000), (14206491/10000000), (7368253/5000000)⟩],
    .empty⟩

theorem checked1064 : row1064.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(89963/250000), (3516821/2500000), (3697997/2500000)⟩],
    .empty⟩

theorem checked1065 : row1065.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3613521/10000000), (13841133/10000000), (231853/156250)⟩],
    .empty⟩

theorem checked1066 : row1066.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3626983/10000000), (1701807/1250000), (14876399/10000000)⟩],
    .empty⟩

theorem checked1067 : row1067.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(145553/400000), (13387339/10000000), (14905497/10000000)⟩],
    .empty⟩

theorem checked1068 : row1068.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3648973/10000000), (2631973/2000000), (7462991/5000000)⟩],
    .empty⟩

theorem checked1069 : row1069.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3657363/10000000), (323303/250000), (3734489/2500000)⟩],
    .empty⟩

theorem checked1070 : row1070.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1831969/5000000), (12704191/10000000), (7470763/5000000)⟩],
    .empty⟩

theorem checked1071 : row1071.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3668649/10000000), (3119041/2500000), (14936803/10000000)⟩],
    .empty⟩

theorem checked1072 : row1072.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3671453/10000000), (12248127/10000000), (2984781/2000000)⟩],
    .empty⟩

theorem checked1073 : row1073.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1824173/5000000), (11987839/10000000), (929303/625000)⟩],
    .empty⟩

theorem checked1074 : row1074.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1823619/5000000), (2942419/2500000), (7420041/5000000)⟩],
    .empty⟩

theorem checked1075 : row1075.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3644137/10000000), (5775817/5000000), (14803497/10000000)⟩],
    .empty⟩

theorem checked1076 : row1076.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1077 : ProjectionRecord :=
  ⟨.defect,
    [⟨(89853/250000), (88353/78125), (14617719/10000000)⟩],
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

end Sharp.Eighteen.Projection

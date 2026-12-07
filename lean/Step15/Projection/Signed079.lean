module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1906013/5000000), (7018599/5000000), (12368183/10000000)⟩],
    .empty⟩

theorem checked1106 : row1106.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3816417/10000000), (14031159/10000000), (6228379/5000000)⟩],
    .empty⟩

theorem checked1107 : row1107.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(752873/2000000), (6901273/5000000), (6268289/5000000)⟩],
    .empty⟩

theorem checked1108 : row1108.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(928007/2500000), (3393197/2500000), (2521529/2000000)⟩],
    .empty⟩

theorem checked1109 : row1109.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(461941/1250000), (133887/100000), (12717807/10000000)⟩],
    .empty⟩

theorem checked1110 : row1110.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3642827/10000000), (822319/625000), (199549/156250)⟩],
    .empty⟩

theorem checked1111 : row1111.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3590051/10000000), (1615581/1250000), (12815817/10000000)⟩],
    .empty⟩

theorem checked1112 : row1112.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3578633/10000000), (12691887/10000000), (12851903/10000000)⟩],
    .empty⟩

theorem checked1113 : row1113.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1802869/5000000), (390417/312500), (12909097/10000000)⟩],
    .empty⟩

theorem checked1114 : row1114.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(451833/1250000), (12328349/10000000), (13003991/10000000)⟩,
     ⟨(2121599/10000000), (6228841/10000000), (3663691/5000000)⟩],
    .empty⟩

theorem checked1115 : row1115.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3658089/10000000), (1525861/1250000), (656879/500000)⟩,
     ⟨(2143357/10000000), (1535603/2500000), (7365719/10000000)⟩],
    .empty⟩

theorem checked1116 : row1116.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3699853/10000000), (483269/400000), (3315781/2500000)⟩,
     ⟨(21643/100000), (1513797/2500000), (3699797/5000000)⟩],
    .empty⟩

theorem checked1117 : row1117.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(233741/625000), (11952977/10000000), (209071/156250)⟩,
     ⟨(1092197/5000000), (5967263/10000000), (7428969/10000000)⟩],
    .empty⟩

theorem checked1118 : row1118.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1119 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(744779/2000000), (11820769/10000000), (13277911/10000000)⟩],
    .empty⟩

theorem checked1119 : row1119.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed079 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1106, checked1106⟩
  | ⟨1, _⟩ => ⟨row1107, checked1107⟩
  | ⟨2, _⟩ => ⟨row1108, checked1108⟩
  | ⟨3, _⟩ => ⟨row1109, checked1109⟩
  | ⟨4, _⟩ => ⟨row1110, checked1110⟩
  | ⟨5, _⟩ => ⟨row1111, checked1111⟩
  | ⟨6, _⟩ => ⟨row1112, checked1112⟩
  | ⟨7, _⟩ => ⟨row1113, checked1113⟩
  | ⟨8, _⟩ => ⟨row1114, checked1114⟩
  | ⟨9, _⟩ => ⟨row1115, checked1115⟩
  | ⟨10, _⟩ => ⟨row1116, checked1116⟩
  | ⟨11, _⟩ => ⟨row1117, checked1117⟩
  | ⟨12, _⟩ => ⟨row1118, checked1118⟩
  | ⟨13, _⟩ => ⟨row1119, checked1119⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

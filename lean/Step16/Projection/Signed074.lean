module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1236489/2500000), (14606541/10000000), (16749661/10000000)⟩],
    .empty⟩

theorem checked1036 : row1036.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4963263/10000000), (226089/156250), (8389423/5000000)⟩],
    .empty⟩

theorem checked1037 : row1037.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4978731/10000000), (3563743/2500000), (16799999/10000000)⟩],
    .empty⟩

theorem checked1038 : row1038.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2484961/5000000), (14011189/10000000), (8393203/5000000)⟩],
    .empty⟩

theorem checked1039 : row1039.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2490757/5000000), (6898043/5000000), (839597/500000)⟩],
    .empty⟩

theorem checked1040 : row1040.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4991083/10000000), (13580909/10000000), (67159/40000)⟩],
    .empty⟩

theorem checked1041 : row1041.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4998583/10000000), (13365729/10000000), (8389973/5000000)⟩],
    .empty⟩

theorem checked1042 : row1042.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1250993/2500000), (1643827/1250000), (8381321/5000000)⟩],
    .empty⟩

theorem checked1043 : row1043.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(622009/1250000), (2579027/2000000), (1670137/1000000)⟩],
    .empty⟩

theorem checked1044 : row1044.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(995429/2000000), (3170081/2500000), (3333911/2000000)⟩],
    .empty⟩

theorem checked1045 : row1045.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(199041/400000), (12466067/10000000), (8315291/5000000)⟩],
    .empty⟩

theorem checked1046 : row1046.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2486347/5000000), (3065209/2500000), (1658457/1000000)⟩,
     ⟨(3294481/10000000), (7134623/10000000), (9709197/10000000)⟩],
    .empty⟩

theorem checked1047 : row1047.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1048 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4945193/10000000), (12028323/10000000), (2063267/1250000)⟩],
    .empty⟩

theorem checked1048 : row1048.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1049 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2448971/5000000), (738981/625000), (16308859/10000000)⟩],
    .empty⟩

theorem checked1049 : row1049.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed074 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1036, checked1036⟩
  | ⟨1, _⟩ => ⟨row1037, checked1037⟩
  | ⟨2, _⟩ => ⟨row1038, checked1038⟩
  | ⟨3, _⟩ => ⟨row1039, checked1039⟩
  | ⟨4, _⟩ => ⟨row1040, checked1040⟩
  | ⟨5, _⟩ => ⟨row1041, checked1041⟩
  | ⟨6, _⟩ => ⟨row1042, checked1042⟩
  | ⟨7, _⟩ => ⟨row1043, checked1043⟩
  | ⟨8, _⟩ => ⟨row1044, checked1044⟩
  | ⟨9, _⟩ => ⟨row1045, checked1045⟩
  | ⟨10, _⟩ => ⟨row1046, checked1046⟩
  | ⟨11, _⟩ => ⟨row1047, checked1047⟩
  | ⟨12, _⟩ => ⟨row1048, checked1048⟩
  | ⟨13, _⟩ => ⟨row1049, checked1049⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

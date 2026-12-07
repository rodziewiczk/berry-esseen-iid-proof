module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(285413/625000), (3621439/2500000), (3326887/2000000)⟩],
    .empty⟩

theorem checked1036 : row1036.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2291441/5000000), (3587297/2500000), (16664349/10000000)⟩],
    .empty⟩

theorem checked1037 : row1037.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1149357/2500000), (14134553/10000000), (16686207/10000000)⟩],
    .empty⟩

theorem checked1038 : row1038.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9181/20000), (2778489/2000000), (16674807/10000000)⟩],
    .empty⟩

theorem checked1039 : row1039.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4601403/10000000), (13677427/10000000), (16680993/10000000)⟩],
    .empty⟩

theorem checked1040 : row1040.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(922081/2000000), (210349/156250), (16679431/10000000)⟩],
    .empty⟩

theorem checked1041 : row1041.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4617463/10000000), (6623621/5000000), (16670231/10000000)⟩],
    .empty⟩

theorem checked1042 : row1042.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4622537/10000000), (6516109/5000000), (16653509/10000000)⟩],
    .empty⟩

theorem checked1043 : row1043.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4598407/10000000), (1597417/1250000), (2074391/1250000)⟩],
    .empty⟩

theorem checked1044 : row1044.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4599427/10000000), (6282309/5000000), (25881/15625)⟩],
    .empty⟩

theorem checked1045 : row1045.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4598387/10000000), (6177677/5000000), (16525371/10000000)⟩],
    .empty⟩

theorem checked1046 : row1046.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(574409/1250000), (12150241/10000000), (8239921/5000000)⟩],
    .empty⟩

theorem checked1047 : row1047.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1142689/2500000), (2383873/2000000), (1640331/1000000)⟩],
    .empty⟩

theorem checked1048 : row1048.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2263199/5000000), (11714869/10000000), (16206089/10000000)⟩],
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

end Sharp.Seventeen.Projection

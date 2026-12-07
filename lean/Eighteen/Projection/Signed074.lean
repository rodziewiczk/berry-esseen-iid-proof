module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(265279/625000), (2877171/2000000), (413479/250000)⟩],
    .empty⟩

theorem checked1036 : row1036.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2129911/5000000), (14249521/10000000), (16569683/10000000)⟩],
    .empty⟩

theorem checked1037 : row1037.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(85471/200000), (7017481/5000000), (4148033/2500000)⟩],
    .empty⟩

theorem checked1038 : row1038.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1067021/2500000), (13794287/10000000), (16582591/10000000)⟩],
    .empty⟩

theorem checked1039 : row1039.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34227/80000), (2715869/2000000), (8294661/5000000)⟩],
    .empty⟩

theorem checked1040 : row1040.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4286873/10000000), (1336433/1000000), (8294143/5000000)⟩],
    .empty⟩

theorem checked1041 : row1041.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2146769/5000000), (6574657/5000000), (8289797/5000000)⟩],
    .empty⟩

theorem checked1042 : row1042.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4298333/10000000), (404199/312500), (103521/62500)⟩],
    .empty⟩

theorem checked1043 : row1043.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(213863/500000), (12683769/10000000), (16507487/10000000)⟩],
    .empty⟩

theorem checked1044 : row1044.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4278233/10000000), (1246927/1000000), (16476641/10000000)⟩],
    .empty⟩

theorem checked1045 : row1045.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4277263/10000000), (2452809/2000000), (16438597/10000000)⟩],
    .empty⟩

theorem checked1046 : row1046.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2137169/5000000), (12059039/10000000), (655739/400000)⟩],
    .empty⟩

theorem checked1047 : row1047.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2126131/5000000), (2957391/2500000), (16318557/10000000)⟩],
    .empty⟩

theorem checked1048 : row1048.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4210463/10000000), (363287/312500), (1612139/1000000)⟩],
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

end Sharp.Eighteen.Projection

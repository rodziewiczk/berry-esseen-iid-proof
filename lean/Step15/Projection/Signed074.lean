module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1079813/2000000), (7376821/5000000), (8445033/5000000)⟩],
    .empty⟩

theorem checked1036 : row1036.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1083509/2000000), (913529/625000), (16918373/10000000)⟩],
    .empty⟩

theorem checked1037 : row1037.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5434061/10000000), (2880327/2000000), (8469339/5000000)⟩],
    .empty⟩

theorem checked1038 : row1038.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2711401/5000000), (14155887/10000000), (16922487/10000000)⟩],
    .empty⟩

theorem checked1039 : row1039.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5435177/10000000), (13940683/10000000), (16927239/10000000)⟩],
    .empty⟩

theorem checked1040 : row1040.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5445391/10000000), (13725407/10000000), (8462147/5000000)⟩],
    .empty⟩

theorem checked1041 : row1041.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(340837/625000), (6755063/5000000), (3382753/2000000)⟩],
    .empty⟩

theorem checked1042 : row1042.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5459137/10000000), (13294911/10000000), (16895763/10000000)⟩],
    .empty⟩

theorem checked1043 : row1043.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(678317/1250000), (13036459/10000000), (8415571/5000000)⟩,
     ⟨(724719/2000000), (3808947/5000000), (199303/200000)⟩],
    .empty⟩

theorem checked1044 : row1044.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5427667/10000000), (6410771/5000000), (3359739/2000000)⟩,
     ⟨(903073/2500000), (3745187/5000000), (4966699/5000000)⟩],
    .empty⟩

theorem checked1045 : row1045.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1356613/2500000), (12606901/10000000), (16759117/10000000)⟩,
     ⟨(3599863/10000000), (3681253/5000000), (4948721/5000000)⟩],
    .empty⟩

theorem checked1046 : row1046.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43383/80000), (12395913/10000000), (16712529/10000000)⟩,
     ⟨(3586289/10000000), (463/640), (9857273/10000000)⟩],
    .empty⟩

theorem checked1047 : row1047.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5391671/10000000), (12161481/10000000), (16631843/10000000)⟩,
     ⟨(1785527/5000000), (7103747/10000000), (9810123/10000000)⟩],
    .empty⟩

theorem checked1048 : row1048.check Seed.band02.val.rho (Seed.band02.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1049 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5341123/10000000), (5978353/5000000), (8217253/5000000)⟩],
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

end Sharp.Step15.Projection

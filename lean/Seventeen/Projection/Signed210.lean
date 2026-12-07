module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1247323/2000000), (3612017/2000000), (14476147/10000000)⟩],
    .empty⟩

theorem checked2940 : row2940.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6263/10000), (17949403/10000000), (739311/500000)⟩],
    .empty⟩

theorem checked2941 : row2941.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(773889/1250000), (17582649/10000000), (3761877/2500000)⟩],
    .empty⟩

theorem checked2942 : row2942.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6116731/10000000), (268941/156250), (7639509/5000000)⟩],
    .empty⟩

theorem checked2943 : row2943.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3046697/5000000), (4230993/2500000), (7778831/5000000)⟩],
    .empty⟩

theorem checked2944 : row2944.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3032253/5000000), (16769153/10000000), (15944061/10000000)⟩],
    .empty⟩

theorem checked2945 : row2945.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1514287/2500000), (16624223/10000000), (1633281/1000000)⟩],
    .empty⟩

theorem checked2946 : row2946.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6061943/10000000), (16437077/10000000), (3333937/2000000)⟩],
    .empty⟩

theorem checked2947 : row2947.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6205189/10000000), (16262389/10000000), (8504077/5000000)⟩],
    .empty⟩

theorem checked2948 : row2948.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(49328/78125), (1604469/1000000), (2161541/1250000)⟩,
     ⟨(4010903/10000000), (2139947/2500000), (5051987/5000000)⟩],
    .empty⟩

theorem checked2949 : row2949.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6415457/10000000), (15812413/10000000), (17549361/10000000)⟩,
     ⟨(2021213/5000000), (65442/78125), (5052051/5000000)⟩],
    .empty⟩

theorem checked2950 : row2950.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1627217/2500000), (3113223/2000000), (3555751/2000000)⟩,
     ⟨(203437/500000), (511823/625000), (2521421/2500000)⟩],
    .empty⟩

theorem checked2951 : row2951.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(824197/1250000), (3061279/2000000), (179801/100000)⟩,
     ⟨(1022421/2500000), (3999041/5000000), (2009633/2000000)⟩],
    .empty⟩

theorem checked2952 : row2952.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1321823/2000000), (15005231/10000000), (18034773/10000000)⟩,
     ⟨(816141/2000000), (3898327/5000000), (9891827/10000000)⟩],
    .empty⟩

theorem checked2953 : row2953.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed210 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2940, checked2940⟩
  | ⟨1, _⟩ => ⟨row2941, checked2941⟩
  | ⟨2, _⟩ => ⟨row2942, checked2942⟩
  | ⟨3, _⟩ => ⟨row2943, checked2943⟩
  | ⟨4, _⟩ => ⟨row2944, checked2944⟩
  | ⟨5, _⟩ => ⟨row2945, checked2945⟩
  | ⟨6, _⟩ => ⟨row2946, checked2946⟩
  | ⟨7, _⟩ => ⟨row2947, checked2947⟩
  | ⟨8, _⟩ => ⟨row2948, checked2948⟩
  | ⟨9, _⟩ => ⟨row2949, checked2949⟩
  | ⟨10, _⟩ => ⟨row2950, checked2950⟩
  | ⟨11, _⟩ => ⟨row2951, checked2951⟩
  | ⟨12, _⟩ => ⟨row2952, checked2952⟩
  | ⟨13, _⟩ => ⟨row2953, checked2953⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

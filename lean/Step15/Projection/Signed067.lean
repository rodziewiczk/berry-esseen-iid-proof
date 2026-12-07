module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8328097/10000000), (2915481/2000000), (2884369/1250000)⟩],
    .empty⟩

theorem checked938 : row938.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(41653/50000), (14550507/10000000), (921393/400000)⟩],
    .empty⟩

theorem checked939 : row939.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8332107/10000000), (14433581/10000000), (22992247/10000000)⟩],
    .empty⟩

theorem checked940 : row940.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1666523/2000000), (7156819/5000000), (22947247/10000000)⟩],
    .empty⟩

theorem checked941 : row941.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8306873/10000000), (14166089/10000000), (22876021/10000000)⟩],
    .empty⟩

theorem checked942 : row942.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1038173/1250000), (14046619/10000000), (11413161/5000000)⟩],
    .empty⟩

theorem checked943 : row943.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8302899/10000000), (2785477/2000000), (2277429/1000000)⟩],
    .empty⟩

theorem checked944 : row944.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8299419/10000000), (3452099/2500000), (4543991/2000000)⟩],
    .empty⟩

theorem checked945 : row945.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8260539/10000000), (341297/250000), (11315537/5000000)⟩],
    .empty⟩

theorem checked946 : row946.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8255077/10000000), (13538339/10000000), (22572281/10000000)⟩,
     ⟨(1192549/2000000), (91001/100000), (345023/250000)⟩],
    .empty⟩

theorem checked947 : row947.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8248629/10000000), (1342501/1000000), (22511271/10000000)⟩,
     ⟨(595633/1000000), (282081/312500), (550771/400000)⟩],
    .empty⟩

theorem checked948 : row948.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256763/312500), (1660727/1250000), (22424911/10000000)⟩,
     ⟨(1486939/2500000), (447521/500000), (13729209/10000000)⟩],
    .empty⟩

theorem checked949 : row949.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1023273/1250000), (13172973/10000000), (4459893/2000000)⟩,
     ⟨(1482109/2500000), (277303/312500), (13649327/10000000)⟩],
    .empty⟩

theorem checked950 : row950.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8123809/10000000), (13060371/10000000), (883419/400000)⟩,
     ⟨(5888443/10000000), (8789421/10000000), (13500133/10000000)⟩],
    .empty⟩

theorem checked951 : row951.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed067 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row938, checked938⟩
  | ⟨1, _⟩ => ⟨row939, checked939⟩
  | ⟨2, _⟩ => ⟨row940, checked940⟩
  | ⟨3, _⟩ => ⟨row941, checked941⟩
  | ⟨4, _⟩ => ⟨row942, checked942⟩
  | ⟨5, _⟩ => ⟨row943, checked943⟩
  | ⟨6, _⟩ => ⟨row944, checked944⟩
  | ⟨7, _⟩ => ⟨row945, checked945⟩
  | ⟨8, _⟩ => ⟨row946, checked946⟩
  | ⟨9, _⟩ => ⟨row947, checked947⟩
  | ⟨10, _⟩ => ⟨row948, checked948⟩
  | ⟨11, _⟩ => ⟨row949, checked949⟩
  | ⟨12, _⟩ => ⟨row950, checked950⟩
  | ⟨13, _⟩ => ⟨row951, checked951⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

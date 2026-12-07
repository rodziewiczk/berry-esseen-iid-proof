module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1922113/2500000), (72229/50000), (11479131/5000000)⟩],
    .empty⟩

theorem checked938 : row938.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7690757/10000000), (2883843/2000000), (22918467/10000000)⟩],
    .empty⟩

theorem checked939 : row939.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(240379/312500), (14302553/10000000), (11438107/5000000)⟩],
    .empty⟩

theorem checked940 : row940.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1538513/2000000), (14182873/10000000), (22831533/10000000)⟩],
    .empty⟩

theorem checked941 : row941.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7670117/10000000), (14037363/10000000), (1422637/625000)⟩],
    .empty⟩

theorem checked942 : row942.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3834343/5000000), (13918159/10000000), (4542559/2000000)⟩],
    .empty⟩

theorem checked943 : row943.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1916581/2500000), (13799193/10000000), (11330529/5000000)⟩],
    .empty⟩

theorem checked944 : row944.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7663031/10000000), (547219/400000), (5651753/2500000)⟩],
    .empty⟩

theorem checked945 : row945.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1525831/2000000), (13532153/10000000), (22520807/10000000)⟩],
    .empty⟩

theorem checked946 : row946.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7624009/10000000), (13418867/10000000), (11231143/5000000)⟩],
    .empty⟩

theorem checked947 : row947.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(380897/500000), (13305797/10000000), (11200771/5000000)⟩],
    .empty⟩

theorem checked948 : row948.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(237169/312500), (6584271/5000000), (22316973/10000000)⟩],
    .empty⟩

theorem checked949 : row949.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1890273/2500000), (326399/250000), (22191651/10000000)⟩],
    .empty⟩

theorem checked950 : row950.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(937839/1250000), (1617953/1250000), (5494399/2500000)⟩],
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

end Sharp.Step16.Projection

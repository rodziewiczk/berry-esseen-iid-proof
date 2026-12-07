module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(357179/500000), (7168189/5000000), (22858831/10000000)⟩],
    .empty⟩

theorem checked938 : row938.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3572347/5000000), (1430857/1000000), (22816021/10000000)⟩],
    .empty⟩

theorem checked939 : row939.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(893111/1250000), (177441/125000), (5692659/2500000)⟩],
    .empty⟩

theorem checked940 : row940.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3572081/5000000), (7037889/5000000), (22722707/10000000)⟩],
    .empty⟩

theorem checked941 : row941.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2226/3125), (1741493/1250000), (566283/250000)⟩],
    .empty⟩

theorem checked942 : row942.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3560319/5000000), (2762583/2000000), (11299223/5000000)⟩],
    .empty⟩

theorem checked943 : row943.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177929/250000), (13694123/10000000), (5635781/2500000)⟩],
    .empty⟩

theorem checked944 : row944.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7086929/10000000), (13547409/10000000), (22457487/10000000)⟩],
    .empty⟩

theorem checked945 : row945.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1770407/2500000), (6717039/5000000), (4479483/2000000)⟩],
    .empty⟩

theorem checked946 : row946.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7075421/10000000), (13320953/10000000), (22334987/10000000)⟩],
    .empty⟩

theorem checked947 : row947.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(883539/1250000), (6604021/5000000), (11135117/5000000)⟩],
    .empty⟩

theorem checked948 : row948.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7041343/10000000), (326809/250000), (22182821/10000000)⟩],
    .empty⟩

theorem checked949 : row949.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7013241/10000000), (12959937/10000000), (11026453/5000000)⟩],
    .empty⟩

theorem checked950 : row950.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(278283/400000), (12847759/10000000), (21834323/10000000)⟩],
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

end Sharp.Seventeen.Projection

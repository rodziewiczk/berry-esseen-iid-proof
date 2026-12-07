module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(667569/1000000), (14247673/10000000), (22780091/10000000)⟩],
    .empty⟩

theorem checked938 : row938.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1335343/2000000), (14220083/10000000), (11368753/5000000)⟩],
    .empty⟩

theorem checked939 : row939.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6676871/10000000), (7053491/5000000), (22692341/10000000)⟩],
    .empty⟩

theorem checked940 : row940.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6676161/10000000), (3496917/2500000), (22644629/10000000)⟩],
    .empty⟩

theorem checked941 : row941.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3328699/5000000), (13845297/10000000), (22574571/10000000)⟩],
    .empty⟩

theorem checked942 : row942.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1663739/2500000), (6863229/5000000), (11260951/5000000)⟩],
    .empty⟩

theorem checked943 : row943.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(133033/200000), (3402441/2500000), (22466781/10000000)⟩],
    .empty⟩

theorem checked944 : row944.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(828093/1250000), (13466933/10000000), (22383117/10000000)⟩],
    .empty⟩

theorem checked945 : row945.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6619721/10000000), (6676893/5000000), (11161617/5000000)⟩],
    .empty⟩

theorem checked946 : row946.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6613843/10000000), (2648169/2000000), (22260991/10000000)⟩],
    .empty⟩

theorem checked947 : row947.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1651779/2500000), (13128121/10000000), (22196419/10000000)⟩],
    .empty⟩

theorem checked948 : row948.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3291333/5000000), (6496911/5000000), (22110267/10000000)⟩],
    .empty⟩

theorem checked949 : row949.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6556147/10000000), (3220397/2500000), (10990219/5000000)⟩],
    .empty⟩

theorem checked950 : row950.check Seed.band02.val.rho (Seed.band02.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6503169/10000000), (6384801/5000000), (4352363/2000000)⟩],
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

end Sharp.Eighteen.Projection

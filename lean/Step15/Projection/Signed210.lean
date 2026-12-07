module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(924071/1250000), (18345423/10000000), (14787139/10000000)⟩],
    .empty⟩

theorem checked2940 : row2940.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7426301/10000000), (9115311/5000000), (3021383/2000000)⟩],
    .empty⟩

theorem checked2941 : row2941.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(293967/400000), (1786703/1000000), (7688747/5000000)⟩],
    .empty⟩

theorem checked2942 : row2942.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(726919/1000000), (8749923/5000000), (7809397/5000000)⟩],
    .empty⟩

theorem checked2943 : row2943.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7256713/10000000), (8611139/5000000), (124339/78125)⟩],
    .empty⟩

theorem checked2944 : row2944.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7256763/10000000), (17096417/10000000), (16339567/10000000)⟩],
    .empty⟩

theorem checked2945 : row2945.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7219147/10000000), (2115849/1250000), (4178013/2500000)⟩,
     ⟨(900987/2000000), (4663313/5000000), (2509799/2500000)⟩],
    .empty⟩

theorem checked2946 : row2946.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7296517/10000000), (4195003/2500000), (8549379/5000000)⟩,
     ⟨(184163/400000), (457537/500000), (10261011/10000000)⟩],
    .empty⟩

theorem checked2947 : row2947.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7434207/10000000), (16579007/10000000), (1742149/1000000)⟩,
     ⟨(1176567/2500000), (8979147/10000000), (5242523/5000000)⟩],
    .empty⟩

theorem checked2948 : row2948.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7564879/10000000), (16362927/10000000), (3543689/2000000)⟩,
     ⟨(2391893/5000000), (4401623/5000000), (10612963/10000000)⟩],
    .empty⟩

theorem checked2949 : row2949.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(153751/200000), (16132269/10000000), (1798901/1000000)⟩,
     ⟨(4826323/10000000), (1724217/2000000), (5313761/5000000)⟩],
    .empty⟩

theorem checked2950 : row2950.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7801343/10000000), (15887577/10000000), (4558167/2500000)⟩,
     ⟨(1215683/2500000), (2108583/2500000), (10623889/10000000)⟩],
    .empty⟩

theorem checked2951 : row2951.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2952 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1976371/2500000), (3125887/2000000), (18448983/10000000)⟩,
     ⟨(4892767/10000000), (8243489/10000000), (10601489/10000000)⟩],
    .empty⟩

theorem checked2952 : row2952.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2953 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1592683/2000000), (15358477/10000000), (4637253/2500000)⟩,
     ⟨(1211133/2500000), (4021957/5000000), (5161121/5000000)⟩],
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

end Sharp.Step15.Projection

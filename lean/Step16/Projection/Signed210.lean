module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(845053/1250000), (4546133/2500000), (7305527/5000000)⟩],
    .empty⟩

theorem checked2940 : row2940.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6790991/10000000), (3614969/2000000), (3730289/2500000)⟩],
    .empty⟩

theorem checked2941 : row2941.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3358143/5000000), (8854699/5000000), (1518203/1000000)⟩],
    .empty⟩

theorem checked2942 : row2942.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(165973/250000), (17340319/10000000), (3853289/2500000)⟩],
    .empty⟩

theorem checked2943 : row2943.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1324527/2000000), (1066211/625000), (15697597/10000000)⟩],
    .empty⟩

theorem checked2944 : row2944.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(82401/125000), (16905097/10000000), (8041369/5000000)⟩],
    .empty⟩

theorem checked2945 : row2945.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1646353/2500000), (16761401/10000000), (16470953/10000000)⟩],
    .empty⟩

theorem checked2946 : row2946.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3294349/5000000), (129491/78125), (16806689/10000000)⟩],
    .empty⟩

theorem checked2947 : row2947.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6744603/10000000), (16403601/10000000), (8573437/5000000)⟩,
     ⟨(534301/1250000), (4420311/5000000), (10151921/10000000)⟩],
    .empty⟩

theorem checked2948 : row2948.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6860497/10000000), (809327/500000), (17430029/10000000)⟩,
     ⟨(67799/156250), (866221/1000000), (10265909/10000000)⟩],
    .empty⟩

theorem checked2949 : row2949.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(696859/1000000), (15954913/10000000), (8843059/5000000)⟩,
     ⟨(4375221/10000000), (1059867/1250000), (10272797/10000000)⟩],
    .empty⟩

theorem checked2950 : row2950.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7068097/10000000), (15709269/10000000), (8957323/5000000)⟩,
     ⟨(2202883/5000000), (8291287/10000000), (5130693/5000000)⟩],
    .empty⟩

theorem checked2951 : row2951.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1789583/2500000), (7725103/5000000), (18115203/10000000)⟩,
     ⟨(4430579/10000000), (4049889/5000000), (1023113/1000000)⟩],
    .empty⟩

theorem checked2952 : row2952.check Seed.band06.val.rho (Seed.band06.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(717161/1000000), (15146817/10000000), (18166767/10000000)⟩,
     ⟨(2203599/5000000), (3948459/5000000), (2505867/2500000)⟩],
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

end Sharp.Step16.Projection

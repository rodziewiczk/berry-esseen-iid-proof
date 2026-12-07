module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1048611/2500000), (450919/312500), (7478247/5000000)⟩],
    .empty⟩

theorem checked1064 : row1064.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1053239/2500000), (2857951/2000000), (15010433/10000000)⟩],
    .empty⟩

theorem checked1065 : row1065.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2114917/5000000), (351591/250000), (15055543/10000000)⟩],
    .empty⟩

theorem checked1066 : row1066.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4244977/10000000), (13837011/10000000), (7545953/5000000)⟩],
    .empty⟩

theorem checked1067 : row1067.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1064573/2500000), (13609949/10000000), (3779903/2500000)⟩],
    .empty⟩

theorem checked1068 : row1068.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(33357/78125), (6691269/5000000), (3784689/2500000)⟩],
    .empty⟩

theorem checked1069 : row1069.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1069779/2500000), (6577431/5000000), (23671/15625)⟩],
    .empty⟩

theorem checked1070 : row1070.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(535811/1250000), (2585401/2000000), (3787943/2500000)⟩],
    .empty⟩

theorem checked1071 : row1071.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(858351/2000000), (6349527/5000000), (3029173/2000000)⟩],
    .empty⟩

theorem checked1072 : row1072.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1073717/2500000), (6235547/5000000), (15131833/10000000)⟩],
    .empty⟩

theorem checked1073 : row1073.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(852929/2000000), (1220107/1000000), (15071173/10000000)⟩],
    .empty⟩

theorem checked1074 : row1074.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4263339/10000000), (1497321/1250000), (3760349/2500000)⟩,
     ⟨(271029/1000000), (6614929/10000000), (867693/1000000)⟩],
    .empty⟩

theorem checked1075 : row1075.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1076 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4259783/10000000), (5880261/5000000), (15003849/10000000)⟩],
    .empty⟩

theorem checked1076 : row1076.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1077 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(840137/2000000), (11515197/10000000), (2963017/2000000)⟩],
    .empty⟩

theorem checked1077 : row1077.check Seed.band02.val.rho (Seed.band02.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed076 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1064, checked1064⟩
  | ⟨1, _⟩ => ⟨row1065, checked1065⟩
  | ⟨2, _⟩ => ⟨row1066, checked1066⟩
  | ⟨3, _⟩ => ⟨row1067, checked1067⟩
  | ⟨4, _⟩ => ⟨row1068, checked1068⟩
  | ⟨5, _⟩ => ⟨row1069, checked1069⟩
  | ⟨6, _⟩ => ⟨row1070, checked1070⟩
  | ⟨7, _⟩ => ⟨row1071, checked1071⟩
  | ⟨8, _⟩ => ⟨row1072, checked1072⟩
  | ⟨9, _⟩ => ⟨row1073, checked1073⟩
  | ⟨10, _⟩ => ⟨row1074, checked1074⟩
  | ⟨11, _⟩ => ⟨row1075, checked1075⟩
  | ⟨12, _⟩ => ⟨row1076, checked1076⟩
  | ⟨13, _⟩ => ⟨row1077, checked1077⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

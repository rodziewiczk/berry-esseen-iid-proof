module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(36933/62500), (13772903/10000000), (3689317/2000000)⟩],
    .empty⟩

theorem checked518 : row518.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5914289/10000000), (6873673/5000000), (368771/200000)⟩],
    .empty⟩

theorem checked519 : row519.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2959333/5000000), (1363461/1000000), (18428343/10000000)⟩],
    .empty⟩

theorem checked520 : row520.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1184481/2000000), (6761001/5000000), (9207991/5000000)⟩],
    .empty⟩

theorem checked521 : row521.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5925501/10000000), (13409531/10000000), (9200743/5000000)⟩],
    .empty⟩

theorem checked522 : row522.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5927949/10000000), (6648603/5000000), (147079/80000)⟩,
     ⟨(4249001/10000000), (1038087/1250000), (2226831/2000000)⟩],
    .empty⟩

theorem checked523 : row523.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2952813/5000000), (6577651/5000000), (18339639/10000000)⟩,
     ⟨(106291/250000), (4118183/5000000), (446093/400000)⟩],
    .empty⟩

theorem checked524 : row524.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1181353/2000000), (6521651/5000000), (18318911/10000000)⟩,
     ⟨(265923/625000), (1634097/2000000), (1396631/1250000)⟩],
    .empty⟩

theorem checked525 : row525.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2953623/5000000), (517259/400000), (4574031/2500000)⟩,
     ⟨(2125167/5000000), (1620903/2000000), (5578999/5000000)⟩],
    .empty⟩

theorem checked526 : row526.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1181413/2000000), (12819831/10000000), (9135649/5000000)⟩,
     ⟨(424559/1000000), (1607693/2000000), (2785429/2500000)⟩],
    .empty⟩

theorem checked527 : row527.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5906219/10000000), (12708379/10000000), (18244451/10000000)⟩,
     ⟨(1060133/2500000), (1993087/2500000), (55621/50000)⟩],
    .empty⟩

theorem checked528 : row528.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1476177/2500000), (1574641/1250000), (4553901/2500000)⟩,
     ⟨(4235157/10000000), (316247/400000), (11105451/10000000)⟩],
    .empty⟩

theorem checked529 : row529.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5866427/10000000), (6226239/5000000), (18134233/10000000)⟩,
     ⟨(2112263/5000000), (7835159/10000000), (1383183/1250000)⟩],
    .empty⟩

theorem checked530 : row530.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2913779/5000000), (12346343/10000000), (17980157/10000000)⟩,
     ⟨(4196149/10000000), (1552047/2000000), (10953567/10000000)⟩],
    .empty⟩

theorem checked531 : row531.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed037 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row518, checked518⟩
  | ⟨1, _⟩ => ⟨row519, checked519⟩
  | ⟨2, _⟩ => ⟨row520, checked520⟩
  | ⟨3, _⟩ => ⟨row521, checked521⟩
  | ⟨4, _⟩ => ⟨row522, checked522⟩
  | ⟨5, _⟩ => ⟨row523, checked523⟩
  | ⟨6, _⟩ => ⟨row524, checked524⟩
  | ⟨7, _⟩ => ⟨row525, checked525⟩
  | ⟨8, _⟩ => ⟨row526, checked526⟩
  | ⟨9, _⟩ => ⟨row527, checked527⟩
  | ⟨10, _⟩ => ⟨row528, checked528⟩
  | ⟨11, _⟩ => ⟨row529, checked529⟩
  | ⟨12, _⟩ => ⟨row530, checked530⟩
  | ⟨13, _⟩ => ⟨row531, checked531⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

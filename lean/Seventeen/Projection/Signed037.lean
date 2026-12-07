module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1259593/2500000), (845867/625000), (18226543/10000000)⟩],
    .empty⟩

theorem checked518 : row518.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5042771/10000000), (6754409/5000000), (18219153/10000000)⟩],
    .empty⟩

theorem checked519 : row519.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5046613/10000000), (13396343/10000000), (18209577/10000000)⟩],
    .empty⟩

theorem checked520 : row520.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1009979/2000000), (6641999/5000000), (4549459/2500000)⟩],
    .empty⟩

theorem checked521 : row521.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5052611/10000000), (6585897/5000000), (18183949/10000000)⟩],
    .empty⟩

theorem checked522 : row522.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5054757/10000000), (652987/500000), (3633587/2000000)⟩],
    .empty⟩

theorem checked523 : row523.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5037873/10000000), (6460761/5000000), (9063211/5000000)⟩],
    .empty⟩

theorem checked524 : row524.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(503887/1000000), (6404899/5000000), (18106261/10000000)⟩],
    .empty⟩

theorem checked525 : row525.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(629911/1250000), (12698251/10000000), (18084031/10000000)⟩],
    .empty⟩

theorem checked526 : row526.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1259781/2500000), (12586891/10000000), (18059749/10000000)⟩],
    .empty⟩

theorem checked527 : row527.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2519189/5000000), (1559937/1250000), (4508359/2500000)⟩],
    .empty⟩

theorem checked528 : row528.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2518523/5000000), (12373313/10000000), (2250639/1250000)⟩],
    .empty⟩

theorem checked529 : row529.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5007561/10000000), (2447107/2000000), (17928977/10000000)⟩],
    .empty⟩

theorem checked530 : row530.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(310839/625000), (6064847/5000000), (17774827/10000000)⟩],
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

end Sharp.Seventeen.Projection

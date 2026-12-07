module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5436803/10000000), (13641237/10000000), (146603/80000)⟩],
    .empty⟩

theorem checked518 : row518.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5441487/10000000), (3403989/2500000), (18317693/10000000)⟩],
    .empty⟩

theorem checked519 : row519.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5445579/10000000), (21099/15625), (2288479/1250000)⟩],
    .empty⟩

theorem checked520 : row520.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2724537/5000000), (2678179/2000000), (1829581/1000000)⟩],
    .empty⟩

theorem checked521 : row521.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5451967/10000000), (1659821/1250000), (18281647/10000000)⟩],
    .empty⟩

theorem checked522 : row522.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2727127/5000000), (13166389/10000000), (9132681/5000000)⟩],
    .empty⟩

theorem checked523 : row523.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1086993/2000000), (13026483/10000000), (18222151/10000000)⟩],
    .empty⟩

theorem checked524 : row524.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1359007/2500000), (1614329/1250000), (9100867/5000000)⟩],
    .empty⟩

theorem checked525 : row525.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217459/400000), (3200739/2500000), (18179251/10000000)⟩],
    .empty⟩

theorem checked526 : row526.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5436303/10000000), (6345733/5000000), (9077361/5000000)⟩],
    .empty⟩

theorem checked527 : row527.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(543551/1000000), (12580169/10000000), (9064083/5000000)⟩],
    .empty⟩

theorem checked528 : row528.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2717047/5000000), (1559137/1250000), (4524901/2500000)⟩,
     ⟨(19491/50000), (1951047/2500000), (2187093/2000000)⟩],
    .empty⟩

theorem checked529 : row529.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(337543/625000), (3083207/2500000), (9010531/5000000)⟩,
     ⟨(1944311/5000000), (3867299/5000000), (10896767/10000000)⟩],
    .empty⟩

theorem checked530 : row530.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5364339/10000000), (12226851/10000000), (17866943/10000000)⟩,
     ⟨(3866193/10000000), (3832281/5000000), (2697943/2500000)⟩],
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

end Sharp.Step16.Projection

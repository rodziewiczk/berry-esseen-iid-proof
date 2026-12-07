module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1174437/2500000), (3361411/2500000), (18145301/10000000)⟩],
    .empty⟩

theorem checked518 : row518.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2350947/5000000), (13420781/10000000), (18138153/10000000)⟩],
    .empty⟩

theorem checked519 : row519.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1176379/2500000), (13308409/10000000), (18128817/10000000)⟩],
    .empty⟩

theorem checked520 : row520.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4708609/10000000), (1319617/1000000), (18117311/10000000)⟩],
    .empty⟩

theorem checked521 : row521.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(36806/78125), (1635509/1250000), (9051827/5000000)⟩],
    .empty⟩

theorem checked522 : row522.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(471319/1000000), (103777/80000), (9043933/5000000)⟩],
    .empty⟩

theorem checked523 : row523.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7341/15625), (12835337/10000000), (902389/500000)⟩],
    .empty⟩

theorem checked524 : row524.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2349589/5000000), (6361861/5000000), (4506959/2500000)⟩],
    .empty⟩

theorem checked525 : row525.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4699571/10000000), (12612287/10000000), (2250727/1250000)⟩],
    .empty⟩

theorem checked526 : row526.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(939883/2000000), (2500747/2000000), (8990871/5000000)⟩],
    .empty⟩

theorem checked527 : row527.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(469871/1000000), (1239751/1000000), (1122227/625000)⟩],
    .empty⟩

theorem checked528 : row528.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2348727/5000000), (12291441/10000000), (17927507/10000000)⟩],
    .empty⟩

theorem checked529 : row529.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4671161/10000000), (6077901/5000000), (17853429/10000000)⟩],
    .empty⟩

theorem checked530 : row530.check Seed.band01.val.rho (Seed.band01.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4638983/10000000), (6025039/5000000), (884963/500000)⟩],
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

end Sharp.Eighteen.Projection

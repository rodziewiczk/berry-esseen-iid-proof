module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(526807/1250000), (13524201/10000000), (16074887/10000000)⟩],
    .empty⟩

theorem checked560 : row560.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(131947/312500), (13460101/10000000), (128713/80000)⟩],
    .empty⟩

theorem checked561 : row561.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4205063/10000000), (1660503/1250000), (1606649/1000000)⟩],
    .empty⟩

theorem checked562 : row562.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(526441/1250000), (1314399/1000000), (16074161/10000000)⟩],
    .empty⟩

theorem checked563 : row563.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2108639/5000000), (812749/625000), (16078529/10000000)⟩],
    .empty⟩

theorem checked564 : row564.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(42223/100000), (514561/400000), (8039811/5000000)⟩],
    .empty⟩

theorem checked565 : row565.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4226581/10000000), (6362067/5000000), (1607747/1000000)⟩],
    .empty⟩

theorem checked566 : row566.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4230109/10000000), (12584331/10000000), (8036051/5000000)⟩],
    .empty⟩

theorem checked567 : row567.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(33863/80000), (12444639/10000000), (16063549/10000000)⟩],
    .empty⟩

theorem checked568 : row568.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4234869/10000000), (12305077/10000000), (16051841/10000000)⟩],
    .empty⟩

theorem checked569 : row569.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2108813/5000000), (12138153/10000000), (500381/312500)⟩],
    .empty⟩

theorem checked570 : row570.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4218051/10000000), (6002061/5000000), (15994329/10000000)⟩],
    .empty⟩

theorem checked571 : row571.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4217683/10000000), (296777/250000), (15973403/10000000)⟩],
    .empty⟩

theorem checked572 : row572.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row573 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(83777/200000), (5869093/5000000), (3167017/2000000)⟩],
    .empty⟩

theorem checked573 : row573.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed040 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row560, checked560⟩
  | ⟨1, _⟩ => ⟨row561, checked561⟩
  | ⟨2, _⟩ => ⟨row562, checked562⟩
  | ⟨3, _⟩ => ⟨row563, checked563⟩
  | ⟨4, _⟩ => ⟨row564, checked564⟩
  | ⟨5, _⟩ => ⟨row565, checked565⟩
  | ⟨6, _⟩ => ⟨row566, checked566⟩
  | ⟨7, _⟩ => ⟨row567, checked567⟩
  | ⟨8, _⟩ => ⟨row568, checked568⟩
  | ⟨9, _⟩ => ⟨row569, checked569⟩
  | ⟨10, _⟩ => ⟨row570, checked570⟩
  | ⟨11, _⟩ => ⟨row571, checked571⟩
  | ⟨12, _⟩ => ⟨row572, checked572⟩
  | ⟨13, _⟩ => ⟨row573, checked573⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

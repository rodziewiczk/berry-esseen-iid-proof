module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4487909/10000000), (3027499/2000000), (6813657/5000000)⟩],
    .empty⟩

theorem checked1554 : row1554.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4480897/10000000), (15004231/10000000), (13775063/10000000)⟩],
    .empty⟩

theorem checked1555 : row1555.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4412157/10000000), (588587/400000), (1387513/1000000)⟩],
    .empty⟩

theorem checked1556 : row1556.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(67857/156250), (14423517/10000000), (558439/400000)⟩],
    .empty⟩

theorem checked1557 : row1557.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4273107/10000000), (565237/400000), (3508173/2500000)⟩],
    .empty⟩

theorem checked1558 : row1558.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4264033/10000000), (13837069/10000000), (7045201/5000000)⟩],
    .empty⟩

theorem checked1559 : row1559.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(535323/1250000), (338553/250000), (56537/40000)⟩],
    .empty⟩

theorem checked1560 : row1560.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4297823/10000000), (662387/500000), (14164419/10000000)⟩],
    .empty⟩

theorem checked1561 : row1561.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4339537/10000000), (6505167/5000000), (2847097/2000000)⟩],
    .empty⟩

theorem checked1562 : row1562.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(879897/2000000), (1285917/1000000), (3600133/2500000)⟩],
    .empty⟩

theorem checked1563 : row1563.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(891257/2000000), (1270219/1000000), (227387/156250)⟩,
     ⟨(632021/2500000), (3220523/5000000), (4005091/5000000)⟩],
    .empty⟩

theorem checked1564 : row1564.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1120683/2500000), (2501349/2000000), (1832681/1250000)⟩,
     ⟨(1275699/5000000), (6323237/10000000), (401419/500000)⟩],
    .empty⟩

theorem checked1565 : row1565.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1566 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4532669/10000000), (6169343/5000000), (14787857/10000000)⟩],
    .empty⟩

theorem checked1566 : row1566.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1567 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1135521/2500000), (12165493/10000000), (7388857/5000000)⟩],
    .empty⟩

theorem checked1567 : row1567.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed111 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1554, checked1554⟩
  | ⟨1, _⟩ => ⟨row1555, checked1555⟩
  | ⟨2, _⟩ => ⟨row1556, checked1556⟩
  | ⟨3, _⟩ => ⟨row1557, checked1557⟩
  | ⟨4, _⟩ => ⟨row1558, checked1558⟩
  | ⟨5, _⟩ => ⟨row1559, checked1559⟩
  | ⟨6, _⟩ => ⟨row1560, checked1560⟩
  | ⟨7, _⟩ => ⟨row1561, checked1561⟩
  | ⟨8, _⟩ => ⟨row1562, checked1562⟩
  | ⟨9, _⟩ => ⟨row1563, checked1563⟩
  | ⟨10, _⟩ => ⟨row1564, checked1564⟩
  | ⟨11, _⟩ => ⟨row1565, checked1565⟩
  | ⟨12, _⟩ => ⟨row1566, checked1566⟩
  | ⟨13, _⟩ => ⟨row1567, checked1567⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

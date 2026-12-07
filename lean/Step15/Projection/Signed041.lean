module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(933419/2000000), (13755837/10000000), (15606607/10000000)⟩],
    .empty⟩

theorem checked574 : row574.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4676121/10000000), (13682483/10000000), (15624537/10000000)⟩],
    .empty⟩

theorem checked575 : row575.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4684339/10000000), (1353387/1000000), (1954847/1250000)⟩],
    .empty⟩

theorem checked576 : row576.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1172931/2500000), (13385257/10000000), (1956169/1250000)⟩],
    .empty⟩

theorem checked577 : row577.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4665631/10000000), (3298631/2500000), (15616797/10000000)⟩],
    .empty⟩

theorem checked578 : row578.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(467129/1000000), (13045939/10000000), (3124053/2000000)⟩,
     ⟨(642881/2000000), (758619/1000000), (9310499/10000000)⟩],
    .empty⟩

theorem checked579 : row579.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2338029/5000000), (6448711/5000000), (15620157/10000000)⟩,
     ⟨(321721/1000000), (7500223/10000000), (4672371/5000000)⟩],
    .empty⟩

theorem checked580 : row580.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2339959/5000000), (3187249/2500000), (1952063/1250000)⟩,
     ⟨(1609957/5000000), (1853507/2500000), (9377567/10000000)⟩],
    .empty⟩

theorem checked581 : row581.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(585357/1250000), (6300341/5000000), (15609341/10000000)⟩,
     ⟨(643091/2000000), (457977/625000), (4686503/5000000)⟩],
    .empty⟩

theorem checked582 : row582.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2342429/5000000), (6226253/5000000), (15598701/10000000)⟩,
     ⟨(3208747/10000000), (7241061/10000000), (9357199/10000000)⟩],
    .empty⟩

theorem checked583 : row583.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4685911/10000000), (12304489/10000000), (7792309/5000000)⟩,
     ⟨(1600899/5000000), (7154341/10000000), (9340539/10000000)⟩],
    .empty⟩

theorem checked584 : row584.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4661889/10000000), (1212517/1000000), (1942303/1250000)⟩,
     ⟨(3193871/10000000), (1413039/2000000), (74551/80000)⟩],
    .empty⟩

theorem checked585 : row585.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4661017/10000000), (1497189/1250000), (1551763/1000000)⟩,
     ⟨(796579/2500000), (1744571/2500000), (1859997/2000000)⟩],
    .empty⟩

theorem checked586 : row586.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2315393/5000000), (11835847/10000000), (3077587/2000000)⟩,
     ⟨(197617/625000), (6886367/10000000), (920221/1000000)⟩],
    .empty⟩

theorem checked587 : row587.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed041 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row574, checked574⟩
  | ⟨1, _⟩ => ⟨row575, checked575⟩
  | ⟨2, _⟩ => ⟨row576, checked576⟩
  | ⟨3, _⟩ => ⟨row577, checked577⟩
  | ⟨4, _⟩ => ⟨row578, checked578⟩
  | ⟨5, _⟩ => ⟨row579, checked579⟩
  | ⟨6, _⟩ => ⟨row580, checked580⟩
  | ⟨7, _⟩ => ⟨row581, checked581⟩
  | ⟨8, _⟩ => ⟨row582, checked582⟩
  | ⟨9, _⟩ => ⟨row583, checked583⟩
  | ⟨10, _⟩ => ⟨row584, checked584⟩
  | ⟨11, _⟩ => ⟨row585, checked585⟩
  | ⟨12, _⟩ => ⟨row586, checked586⟩
  | ⟨13, _⟩ => ⟨row587, checked587⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

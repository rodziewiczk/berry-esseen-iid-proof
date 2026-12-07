module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4183829/10000000), (841941/625000), (16722203/10000000)⟩],
    .empty⟩

theorem checked546 : row546.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1047473/2500000), (6708701/5000000), (522723/312500)⟩],
    .empty⟩

theorem checked547 : row547.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4173869/10000000), (2650219/2000000), (8349219/5000000)⟩],
    .empty⟩

theorem checked548 : row548.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(522331/1250000), (1639783/1250000), (16697441/10000000)⟩],
    .empty⟩

theorem checked549 : row549.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(418277/1000000), (1623193/1250000), (16693469/10000000)⟩],
    .empty⟩

theorem checked550 : row550.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2093113/5000000), (12852951/10000000), (333731/200000)⟩],
    .empty⟩

theorem checked551 : row551.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261813/625000), (12720501/10000000), (16676711/10000000)⟩],
    .empty⟩

theorem checked552 : row552.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4191109/10000000), (12588211/10000000), (16663979/10000000)⟩],
    .empty⟩

theorem checked553 : row553.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4192523/10000000), (389253/312500), (260131/156250)⟩],
    .empty⟩

theorem checked554 : row554.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1044203/2500000), (307461/250000), (1037931/625000)⟩],
    .empty⟩

theorem checked555 : row555.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088417/5000000), (6085613/5000000), (16585713/10000000)⟩],
    .empty⟩

theorem checked556 : row556.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088077/5000000), (6022727/5000000), (16561749/10000000)⟩],
    .empty⟩

theorem checked557 : row557.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4174769/10000000), (5959929/5000000), (16535033/10000000)⟩],
    .empty⟩

theorem checked558 : row558.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4144381/10000000), (5897227/5000000), (16384161/10000000)⟩],
    .empty⟩

theorem checked559 : row559.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed039 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row546, checked546⟩
  | ⟨1, _⟩ => ⟨row547, checked547⟩
  | ⟨2, _⟩ => ⟨row548, checked548⟩
  | ⟨3, _⟩ => ⟨row549, checked549⟩
  | ⟨4, _⟩ => ⟨row550, checked550⟩
  | ⟨5, _⟩ => ⟨row551, checked551⟩
  | ⟨6, _⟩ => ⟨row552, checked552⟩
  | ⟨7, _⟩ => ⟨row553, checked553⟩
  | ⟨8, _⟩ => ⟨row554, checked554⟩
  | ⟨9, _⟩ => ⟨row555, checked555⟩
  | ⟨10, _⟩ => ⟨row556, checked556⟩
  | ⟨11, _⟩ => ⟨row557, checked557⟩
  | ⟨12, _⟩ => ⟨row558, checked558⟩
  | ⟨13, _⟩ => ⟨row559, checked559⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(293081/625000), (763727/500000), (4330957/2500000)⟩],
    .empty⟩

theorem checked1498 : row1498.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4696501/10000000), (3764017/2500000), (8673363/5000000)⟩],
    .empty⟩

theorem checked1499 : row1499.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235959/500000), (14777987/10000000), (4344969/2500000)⟩],
    .empty⟩

theorem checked1500 : row1500.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2369347/5000000), (14499211/10000000), (17399269/10000000)⟩],
    .empty⟩

theorem checked1501 : row1501.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(118873/250000), (14219893/10000000), (17405153/10000000)⟩],
    .empty⟩

theorem checked1502 : row1502.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(595969/1250000), (2788037/2000000), (3479557/2000000)⟩],
    .empty⟩

theorem checked1503 : row1503.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4777103/10000000), (6830121/5000000), (17377427/10000000)⟩],
    .empty⟩

theorem checked1504 : row1504.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4764579/10000000), (417333/312500), (8660707/5000000)⟩],
    .empty⟩

theorem checked1505 : row1505.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4766777/10000000), (13074669/10000000), (4319/2500)⟩],
    .empty⟩

theorem checked1506 : row1506.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(595667/1250000), (12798617/10000000), (17218399/10000000)⟩],
    .empty⟩

theorem checked1507 : row1507.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(147919/312500), (195227/156250), (17115703/10000000)⟩],
    .empty⟩

theorem checked1508 : row1508.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1181159/2500000), (3056711/2500000), (4258671/2500000)⟩],
    .empty⟩

theorem checked1509 : row1509.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4694209/10000000), (11935261/10000000), (16920137/10000000)⟩],
    .empty⟩

theorem checked1510 : row1510.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2315667/5000000), (5834329/5000000), (16648869/10000000)⟩],
    .empty⟩

theorem checked1511 : row1511.check Seed.band03.val.rho (Seed.band03.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed107 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1498, checked1498⟩
  | ⟨1, _⟩ => ⟨row1499, checked1499⟩
  | ⟨2, _⟩ => ⟨row1500, checked1500⟩
  | ⟨3, _⟩ => ⟨row1501, checked1501⟩
  | ⟨4, _⟩ => ⟨row1502, checked1502⟩
  | ⟨5, _⟩ => ⟨row1503, checked1503⟩
  | ⟨6, _⟩ => ⟨row1504, checked1504⟩
  | ⟨7, _⟩ => ⟨row1505, checked1505⟩
  | ⟨8, _⟩ => ⟨row1506, checked1506⟩
  | ⟨9, _⟩ => ⟨row1507, checked1507⟩
  | ⟨10, _⟩ => ⟨row1508, checked1508⟩
  | ⟨11, _⟩ => ⟨row1509, checked1509⟩
  | ⟨12, _⟩ => ⟨row1510, checked1510⟩
  | ⟨13, _⟩ => ⟨row1511, checked1511⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

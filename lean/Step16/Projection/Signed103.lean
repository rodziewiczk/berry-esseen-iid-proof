module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(229963/312500), (15618051/10000000), (2712723/1250000)⟩],
    .empty⟩

theorem checked1442 : row1442.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3676787/5000000), (3856287/2500000), (21651399/10000000)⟩],
    .empty⟩

theorem checked1443 : row1443.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7368727/10000000), (15191833/10000000), (1080779/500000)⟩],
    .empty⟩

theorem checked1444 : row1444.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115321/156250), (7479283/5000000), (21570447/10000000)⟩],
    .empty⟩

theorem checked1445 : row1445.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(736553/1000000), (918657/625000), (21492829/10000000)⟩],
    .empty⟩

theorem checked1446 : row1446.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(737059/1000000), (3616407/2500000), (857191/400000)⟩],
    .empty⟩

theorem checked1447 : row1447.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3686123/5000000), (1779131/1250000), (21357991/10000000)⟩],
    .empty⟩

theorem checked1448 : row1448.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(733593/1000000), (13961229/10000000), (21243637/10000000)⟩],
    .empty⟩

theorem checked1449 : row1449.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(458173/625000), (2745911/2000000), (2644389/1250000)⟩],
    .empty⟩

theorem checked1450 : row1450.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(729919/1000000), (13479549/10000000), (10517941/5000000)⟩],
    .empty⟩

theorem checked1451 : row1451.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(29149/40000), (13258241/10000000), (10465653/5000000)⟩],
    .empty⟩

theorem checked1452 : row1452.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7239027/10000000), (13001213/10000000), (20786831/10000000)⟩],
    .empty⟩

theorem checked1453 : row1453.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1805101/2500000), (1278109/1000000), (20666961/10000000)⟩],
    .empty⟩

theorem checked1454 : row1454.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(886983/1250000), (6268397/5000000), (10145517/5000000)⟩],
    .empty⟩

theorem checked1455 : row1455.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed103 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1442, checked1442⟩
  | ⟨1, _⟩ => ⟨row1443, checked1443⟩
  | ⟨2, _⟩ => ⟨row1444, checked1444⟩
  | ⟨3, _⟩ => ⟨row1445, checked1445⟩
  | ⟨4, _⟩ => ⟨row1446, checked1446⟩
  | ⟨5, _⟩ => ⟨row1447, checked1447⟩
  | ⟨6, _⟩ => ⟨row1448, checked1448⟩
  | ⟨7, _⟩ => ⟨row1449, checked1449⟩
  | ⟨8, _⟩ => ⟨row1450, checked1450⟩
  | ⟨9, _⟩ => ⟨row1451, checked1451⟩
  | ⟨10, _⟩ => ⟨row1452, checked1452⟩
  | ⟨11, _⟩ => ⟨row1453, checked1453⟩
  | ⟨12, _⟩ => ⟨row1454, checked1454⟩
  | ⟨13, _⟩ => ⟨row1455, checked1455⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

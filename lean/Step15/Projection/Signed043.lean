module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4062709/10000000), (3411233/2500000), (7088747/5000000)⟩],
    .empty⟩

theorem checked602 : row602.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1018161/2500000), (678049/500000), (14210089/10000000)⟩],
    .empty⟩

theorem checked603 : row603.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(163273/400000), (3350431/2500000), (3559629/2500000)⟩],
    .empty⟩

theorem checked604 : row604.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4090217/10000000), (1324233/1000000), (7131399/5000000)⟩],
    .empty⟩

theorem checked605 : row605.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2048893/5000000), (6541413/5000000), (14282961/10000000)⟩],
    .empty⟩

theorem checked606 : row606.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2035939/5000000), (12879861/10000000), (3564349/2500000)⟩],
    .empty⟩

theorem checked607 : row607.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1019429/2500000), (3180037/2500000), (7134777/5000000)⟩,
     ⟨(543659/2000000), (1418149/2000000), (4223353/5000000)⟩],
    .empty⟩

theorem checked608 : row608.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(510331/1250000), (3140103/2500000), (571107/400000)⟩,
     ⟨(679981/2500000), (1749517/2500000), (8483067/10000000)⟩],
    .empty⟩

theorem checked609 : row609.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1021663/2500000), (12400681/10000000), (223153/156250)⟩,
     ⟨(2717127/10000000), (690513/1000000), (8493781/10000000)⟩],
    .empty⟩

theorem checked610 : row610.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2044853/5000000), (2448197/2000000), (14281939/10000000)⟩,
     ⟨(542031/2000000), (1702991/2500000), (1060169/1250000)⟩],
    .empty⟩

theorem checked611 : row611.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4091791/10000000), (2416271/2000000), (285563/200000)⟩,
     ⟨(2702723/10000000), (1679651/2500000), (2116699/2500000)⟩],
    .empty⟩

theorem checked612 : row612.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4092889/10000000), (5960911/5000000), (7135231/5000000)⟩,
     ⟨(1347411/5000000), (3312541/5000000), (84501/100000)⟩],
    .empty⟩

theorem checked613 : row613.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(818597/2000000), (735151/625000), (14258911/10000000)⟩,
     ⟨(67161/250000), (1306287/2000000), (8431253/10000000)⟩],
    .empty⟩

theorem checked614 : row614.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(505593/1250000), (11573761/10000000), (7060831/5000000)⟩,
     ⟨(2663967/10000000), (80407/125000), (1042199/1250000)⟩],
    .empty⟩

theorem checked615 : row615.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed043 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row602, checked602⟩
  | ⟨1, _⟩ => ⟨row603, checked603⟩
  | ⟨2, _⟩ => ⟨row604, checked604⟩
  | ⟨3, _⟩ => ⟨row605, checked605⟩
  | ⟨4, _⟩ => ⟨row606, checked606⟩
  | ⟨5, _⟩ => ⟨row607, checked607⟩
  | ⟨6, _⟩ => ⟨row608, checked608⟩
  | ⟨7, _⟩ => ⟨row609, checked609⟩
  | ⟨8, _⟩ => ⟨row610, checked610⟩
  | ⟨9, _⟩ => ⟨row611, checked611⟩
  | ⟨10, _⟩ => ⟨row612, checked612⟩
  | ⟨11, _⟩ => ⟨row613, checked613⟩
  | ⟨12, _⟩ => ⟨row614, checked614⟩
  | ⟨13, _⟩ => ⟨row615, checked615⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

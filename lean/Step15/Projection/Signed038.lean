module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(697537/1250000), (13767873/10000000), (17717311/10000000)⟩],
    .empty⟩

theorem checked532 : row532.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5587121/10000000), (13726841/10000000), (17717141/10000000)⟩],
    .empty⟩

theorem checked533 : row533.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2796627/5000000), (13604327/10000000), (22143/12500)⟩],
    .empty⟩

theorem checked534 : row534.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1119737/2000000), (13481897/10000000), (2213639/1250000)⟩],
    .empty⟩

theorem checked535 : row535.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2801703/5000000), (6679781/5000000), (17701299/10000000)⟩],
    .empty⟩

theorem checked536 : row536.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350463/625000), (1654667/1250000), (8845491/5000000)⟩,
     ⟨(1991921/5000000), (4065437/5000000), (666487/625000)⟩],
    .empty⟩

theorem checked537 : row537.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1402671/2500000), (13115231/10000000), (17678187/10000000)⟩,
     ⟨(3987567/10000000), (8059677/10000000), (5345603/5000000)⟩],
    .empty⟩

theorem checked538 : row538.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(558911/1000000), (259263/200000), (2204489/1250000)⟩,
     ⟨(1994941/5000000), (7985851/10000000), (5355343/5000000)⟩],
    .empty⟩

theorem checked539 : row539.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1397729/2500000), (6420663/5000000), (17618291/10000000)⟩,
     ⟨(1992731/5000000), (3957199/5000000), (10697791/10000000)⟩],
    .empty⟩

theorem checked540 : row540.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2795989/5000000), (6359831/5000000), (17598257/10000000)⟩,
     ⟨(124397/312500), (7842827/10000000), (5341743/5000000)⟩],
    .empty⟩

theorem checked541 : row541.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5592293/10000000), (3149543/2500000), (4393959/2500000)⟩,
     ⟨(9939/25000), (3885577/5000000), (10667769/10000000)⟩],
    .empty⟩

theorem checked542 : row542.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5591857/10000000), (12476867/10000000), (351021/200000)⟩,
     ⟨(794029/2000000), (3849697/5000000), (10650637/10000000)⟩],
    .empty⟩

theorem checked543 : row543.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1118127/2000000), (1544799/1250000), (17523817/10000000)⟩,
     ⟨(24777/62500), (1906889/2500000), (10632013/10000000)⟩],
    .empty⟩

theorem checked544 : row544.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5519829/10000000), (305131/250000), (69321/40000)⟩,
     ⟨(3933263/10000000), (1508669/2000000), (2626951/2500000)⟩],
    .empty⟩

theorem checked545 : row545.check Seed.band01.val.rho (Seed.band01.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed038 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row532, checked532⟩
  | ⟨1, _⟩ => ⟨row533, checked533⟩
  | ⟨2, _⟩ => ⟨row534, checked534⟩
  | ⟨3, _⟩ => ⟨row535, checked535⟩
  | ⟨4, _⟩ => ⟨row536, checked536⟩
  | ⟨5, _⟩ => ⟨row537, checked537⟩
  | ⟨6, _⟩ => ⟨row538, checked538⟩
  | ⟨7, _⟩ => ⟨row539, checked539⟩
  | ⟨8, _⟩ => ⟨row540, checked540⟩
  | ⟨9, _⟩ => ⟨row541, checked541⟩
  | ⟨10, _⟩ => ⟨row542, checked542⟩
  | ⟨11, _⟩ => ⟨row543, checked543⟩
  | ⟨12, _⟩ => ⟨row544, checked544⟩
  | ⟨13, _⟩ => ⟨row545, checked545⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

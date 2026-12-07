module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3786437/10000000), (6794619/5000000), (6738933/5000000)⟩],
    .empty⟩

theorem checked616 : row616.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(94553/250000), (1350211/1000000), (844663/625000)⟩],
    .empty⟩

theorem checked617 : row617.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3790823/10000000), (13337511/10000000), (13546991/10000000)⟩],
    .empty⟩

theorem checked618 : row618.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3798759/10000000), (13172757/10000000), (3393759/2500000)⟩],
    .empty⟩

theorem checked619 : row619.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3805891/10000000), (3251969/2500000), (2719753/2000000)⟩],
    .empty⟩

theorem checked620 : row620.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(476523/1250000), (6421449/5000000), (2723641/2000000)⟩,
     ⟨(2475569/10000000), (3489513/5000000), (248979/312500)⟩],
    .empty⟩

theorem checked621 : row621.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1892491/5000000), (3158437/2500000), (2718117/2000000)⟩,
     ⟨(495127/2000000), (343999/500000), (3999989/5000000)⟩],
    .empty⟩

theorem checked622 : row622.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3789507/10000000), (1246857/1000000), (13601677/10000000)⟩,
     ⟨(2476487/10000000), (847989/1250000), (8036991/10000000)⟩],
    .empty⟩

theorem checked623 : row623.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3793107/10000000), (6151693/5000000), (170107/125000)⟩,
     ⟨(2474199/10000000), (6687583/10000000), (402729/500000)⟩],
    .empty⟩

theorem checked624 : row624.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(948939/2500000), (12138227/10000000), (13611269/10000000)⟩,
     ⟨(123333/500000), (823879/1250000), (8041601/10000000)⟩],
    .empty⟩

theorem checked625 : row625.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(759487/2000000), (5986563/5000000), (13609837/10000000)⟩,
     ⟨(2458653/10000000), (3247147/5000000), (8026373/10000000)⟩],
    .empty⟩

theorem checked626 : row626.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3798121/10000000), (5904057/5000000), (6802151/5000000)⟩,
     ⟨(1225083/5000000), (3198703/5000000), (100111/125000)⟩],
    .empty⟩

theorem checked627 : row627.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3797799/10000000), (1455403/1250000), (135947/100000)⟩,
     ⟨(2441187/10000000), (6300407/10000000), (798911/1000000)⟩],
    .empty⟩

theorem checked628 : row628.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(471989/1250000), (11478607/10000000), (13496877/10000000)⟩,
     ⟨(302479/1250000), (1550231/2500000), (1580139/2000000)⟩],
    .empty⟩

theorem checked629 : row629.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed044 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row616, checked616⟩
  | ⟨1, _⟩ => ⟨row617, checked617⟩
  | ⟨2, _⟩ => ⟨row618, checked618⟩
  | ⟨3, _⟩ => ⟨row619, checked619⟩
  | ⟨4, _⟩ => ⟨row620, checked620⟩
  | ⟨5, _⟩ => ⟨row621, checked621⟩
  | ⟨6, _⟩ => ⟨row622, checked622⟩
  | ⟨7, _⟩ => ⟨row623, checked623⟩
  | ⟨8, _⟩ => ⟨row624, checked624⟩
  | ⟨9, _⟩ => ⟨row625, checked625⟩
  | ⟨10, _⟩ => ⟨row626, checked626⟩
  | ⟨11, _⟩ => ⟨row627, checked627⟩
  | ⟨12, _⟩ => ⟨row628, checked628⟩
  | ⟨13, _⟩ => ⟨row629, checked629⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(344167/1000000), (3351009/2500000), (332633/250000)⟩],
    .empty⟩

theorem checked616 : row616.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(688053/2000000), (13320721/10000000), (13344901/10000000)⟩],
    .empty⟩

theorem checked617 : row617.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1724407/5000000), (13159449/10000000), (6690027/5000000)⟩],
    .empty⟩

theorem checked618 : row618.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3456649/10000000), (12997879/10000000), (13410799/10000000)⟩],
    .empty⟩

theorem checked619 : row619.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1717839/5000000), (12795111/10000000), (6698503/5000000)⟩],
    .empty⟩

theorem checked620 : row620.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1720991/5000000), (6316477/5000000), (2683831/2000000)⟩],
    .empty⟩

theorem checked621 : row621.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1723737/5000000), (2494119/2000000), (6718481/5000000)⟩],
    .empty⟩

theorem checked622 : row622.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(863031/2500000), (3077017/2500000), (1681307/1250000)⟩],
    .empty⟩

theorem checked623 : row623.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(863977/2500000), (6072703/5000000), (6729833/5000000)⟩,
     ⟨(565123/2500000), (3291101/5000000), (3951829/5000000)⟩],
    .empty⟩

theorem checked624 : row624.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8647/25000), (2396529/2000000), (13464627/10000000)⟩,
     ⟨(2253777/10000000), (6487641/10000000), (1578639/2000000)⟩],
    .empty⟩

theorem checked625 : row625.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3460781/10000000), (5909909/5000000), (13465371/10000000)⟩,
     ⟨(2246653/10000000), (1598211/2500000), (3940279/5000000)⟩],
    .empty⟩

theorem checked626 : row626.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3461829/10000000), (11656961/10000000), (2692387/2000000)⟩,
     ⟨(2239111/10000000), (787231/1250000), (1966433/2500000)⟩],
    .empty⟩

theorem checked627 : row627.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3461929/10000000), (2873527/2500000), (3363589/2500000)⟩,
     ⟨(2231139/10000000), (6202693/10000000), (1569741/2000000)⟩],
    .empty⟩

theorem checked628 : row628.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1720701/5000000), (11337881/10000000), (1669511/1250000)⟩,
     ⟨(2213737/10000000), (3052573/5000000), (7774953/10000000)⟩],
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

end Sharp.Step16.Projection

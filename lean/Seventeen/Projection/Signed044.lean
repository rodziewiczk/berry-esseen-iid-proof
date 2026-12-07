module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(791091/2500000), (332127/250000), (263721/200000)⟩],
    .empty⟩

theorem checked616 : row616.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(632511/2000000), (6600971/5000000), (13226199/10000000)⟩],
    .empty⟩

theorem checked617 : row617.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3170607/10000000), (6520297/5000000), (3315477/2500000)⟩],
    .empty⟩

theorem checked618 : row618.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(317799/1000000), (6439473/5000000), (2658639/2000000)⟩],
    .empty⟩

theorem checked619 : row619.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(395033/1250000), (1584841/1250000), (13282531/10000000)⟩],
    .empty⟩

theorem checked620 : row620.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24736/78125), (12516487/10000000), (6652593/5000000)⟩],
    .empty⟩

theorem checked621 : row621.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(792847/2500000), (6177021/5000000), (2664697/2000000)⟩],
    .empty⟩

theorem checked622 : row622.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3175779/10000000), (6095713/5000000), (13337457/10000000)⟩],
    .empty⟩

theorem checked623 : row623.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(635871/2000000), (6014337/5000000), (13347131/10000000)⟩],
    .empty⟩

theorem checked624 : row624.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1591047/5000000), (593291/500000), (13352541/10000000)⟩],
    .empty⟩

theorem checked625 : row625.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(397997/1250000), (117029/100000), (333843/250000)⟩],
    .empty⟩

theorem checked626 : row626.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3184983/10000000), (2884987/2500000), (834419/625000)⟩,
     ⟨(2067749/10000000), (1555659/2500000), (7766777/10000000)⟩],
    .empty⟩

theorem checked627 : row627.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row628 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(31851/100000), (11381633/10000000), (1334353/1000000)⟩],
    .empty⟩

theorem checked628 : row628.check Seed.band01.val.rho (Seed.band01.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row629 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3165849/10000000), (2806479/2500000), (13245359/10000000)⟩],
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

end Sharp.Seventeen.Projection

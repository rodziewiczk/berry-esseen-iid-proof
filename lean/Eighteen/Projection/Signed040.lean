module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3919141/10000000), (1342871/1000000), (15982671/10000000)⟩],
    .empty⟩

theorem checked560 : row560.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962909/5000000), (2673337/2000000), (15993877/10000000)⟩],
    .empty⟩

theorem checked561 : row561.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1955181/5000000), (1649103/1250000), (15970163/10000000)⟩],
    .empty⟩

theorem checked562 : row562.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3915657/10000000), (1631599/1250000), (1996817/1250000)⟩],
    .empty⟩

theorem checked563 : row563.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3920239/10000000), (807049/625000), (7987741/5000000)⟩],
    .empty⟩

theorem checked564 : row564.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(30657/78125), (12772821/10000000), (1996629/1250000)⟩],
    .empty⟩

theorem checked565 : row565.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1963609/5000000), (3158231/2500000), (997951/625000)⟩],
    .empty⟩

theorem checked566 : row566.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1964797/5000000), (6246557/5000000), (7979033/5000000)⟩],
    .empty⟩

theorem checked567 : row567.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(245701/625000), (12353411/10000000), (3189123/2000000)⟩],
    .empty⟩

theorem checked568 : row568.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3915643/10000000), (3046923/2500000), (15906241/10000000)⟩],
    .empty⟩

theorem checked569 : row569.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3915733/10000000), (6025673/5000000), (992959/625000)⟩],
    .empty⟩

theorem checked570 : row570.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3915047/10000000), (5959087/5000000), (15865243/10000000)⟩],
    .empty⟩

theorem checked571 : row571.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3913581/10000000), (11785127/10000000), (3959993/2500000)⟩],
    .empty⟩

theorem checked572 : row572.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1942677/5000000), (466089/400000), (7848387/5000000)⟩],
    .empty⟩

theorem checked573 : row573.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed040 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row560, checked560⟩
  | ⟨1, _⟩ => ⟨row561, checked561⟩
  | ⟨2, _⟩ => ⟨row562, checked562⟩
  | ⟨3, _⟩ => ⟨row563, checked563⟩
  | ⟨4, _⟩ => ⟨row564, checked564⟩
  | ⟨5, _⟩ => ⟨row565, checked565⟩
  | ⟨6, _⟩ => ⟨row566, checked566⟩
  | ⟨7, _⟩ => ⟨row567, checked567⟩
  | ⟨8, _⟩ => ⟨row568, checked568⟩
  | ⟨9, _⟩ => ⟨row569, checked569⟩
  | ⟨10, _⟩ => ⟨row570, checked570⟩
  | ⟨11, _⟩ => ⟨row571, checked571⟩
  | ⟨12, _⟩ => ⟨row572, checked572⟩
  | ⟨13, _⟩ => ⟨row573, checked573⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

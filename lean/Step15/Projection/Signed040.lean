module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4974913/10000000), (3444183/2500000), (652571/400000)⟩],
    .empty⟩

theorem checked560 : row560.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4983821/10000000), (6856071/5000000), (16327571/10000000)⟩],
    .empty⟩

theorem checked561 : row561.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2479663/5000000), (1691301/1250000), (8149391/5000000)⟩],
    .empty⟩

theorem checked562 : row562.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2483331/5000000), (3347557/2500000), (16305567/10000000)⟩],
    .empty⟩

theorem checked563 : row563.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(994637/2000000), (6625037/5000000), (1630907/1000000)⟩],
    .empty⟩

theorem checked564 : row564.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4978879/10000000), (2621993/2000000), (8154659/5000000)⟩,
     ⟨(1732981/5000000), (3885489/5000000), (4874797/5000000)⟩],
    .empty⟩

theorem checked565 : row565.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4983731/10000000), (6484961/5000000), (815317/500000)⟩,
     ⟨(867277/2500000), (3844931/5000000), (4890489/5000000)⟩],
    .empty⟩

theorem checked566 : row566.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4987727/10000000), (3207491/2500000), (8150083/5000000)⟩,
     ⟨(1736123/5000000), (7608529/10000000), (4905787/5000000)⟩],
    .empty⟩

theorem checked567 : row567.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(998171/2000000), (198283/156250), (16290827/10000000)⟩,
     ⟨(1733943/5000000), (7527001/10000000), (245113/250000)⟩],
    .empty⟩

theorem checked568 : row568.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(312069/625000), (3137597/2500000), (1017397/625000)⟩,
     ⟨(865611/2500000), (7445301/10000000), (244809/250000)⟩],
    .empty⟩

theorem checked569 : row569.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2485173/5000000), (6189913/5000000), (16234713/10000000)⟩,
     ⟨(863929/2500000), (1472219/2000000), (4886863/5000000)⟩],
    .empty⟩

theorem checked570 : row570.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(497081/1000000), (12240397/10000000), (16216131/10000000)⟩,
     ⟨(3449441/10000000), (1455829/2000000), (4879067/5000000)⟩],
    .empty⟩

theorem checked571 : row571.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(497037/1000000), (12101899/10000000), (3238901/2000000)⟩,
     ⟨(688549/2000000), (719709/1000000), (9740833/10000000)⟩],
    .empty⟩

theorem checked572 : row572.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1234377/2500000), (11968803/10000000), (321123/200000)⟩,
     ⟨(68339/200000), (3554397/5000000), (4819607/5000000)⟩],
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

end Sharp.Step15.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2993851/10000000), (13814333/10000000), (12078483/10000000)⟩],
    .empty⟩

theorem checked1106 : row1106.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(743441/2500000), (3423791/2500000), (12164441/10000000)⟩],
    .empty⟩

theorem checked1107 : row1107.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(586131/2000000), (6732991/5000000), (12241259/10000000)⟩],
    .empty⟩

theorem checked1108 : row1108.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(721829/2500000), (13235607/10000000), (2461789/2000000)⟩],
    .empty⟩

theorem checked1109 : row1109.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(710951/2500000), (13004129/10000000), (77297/62500)⟩],
    .empty⟩

theorem checked1110 : row1110.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1400089/5000000), (3192911/2500000), (620851/500000)⟩],
    .empty⟩

theorem checked1111 : row1111.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(172281/625000), (2507649/2000000), (1557187/1250000)⟩],
    .empty⟩

theorem checked1112 : row1112.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2750503/10000000), (6152247/5000000), (12489011/10000000)⟩],
    .empty⟩

theorem checked1113 : row1113.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2771453/10000000), (12105433/10000000), (2508339/2000000)⟩],
    .empty⟩

theorem checked1114 : row1114.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1403501/5000000), (5993267/5000000), (3169347/2500000)⟩],
    .empty⟩

theorem checked1115 : row1115.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(56823/200000), (11863813/10000000), (6402349/5000000)⟩],
    .empty⟩

theorem checked1116 : row1116.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(287381/1000000), (2934347/2500000), (1615443/1250000)⟩],
    .empty⟩

theorem checked1117 : row1117.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2880937/10000000), (11567467/10000000), (6498009/5000000)⟩],
    .empty⟩

theorem checked1118 : row1118.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1119 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(722083/2500000), (2859199/2500000), (812041/625000)⟩],
    .empty⟩

theorem checked1119 : row1119.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed079 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1106, checked1106⟩
  | ⟨1, _⟩ => ⟨row1107, checked1107⟩
  | ⟨2, _⟩ => ⟨row1108, checked1108⟩
  | ⟨3, _⟩ => ⟨row1109, checked1109⟩
  | ⟨4, _⟩ => ⟨row1110, checked1110⟩
  | ⟨5, _⟩ => ⟨row1111, checked1111⟩
  | ⟨6, _⟩ => ⟨row1112, checked1112⟩
  | ⟨7, _⟩ => ⟨row1113, checked1113⟩
  | ⟨8, _⟩ => ⟨row1114, checked1114⟩
  | ⟨9, _⟩ => ⟨row1115, checked1115⟩
  | ⟨10, _⟩ => ⟨row1116, checked1116⟩
  | ⟨11, _⟩ => ⟨row1117, checked1117⟩
  | ⟨12, _⟩ => ⟨row1118, checked1118⟩
  | ⟨13, _⟩ => ⟨row1119, checked1119⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

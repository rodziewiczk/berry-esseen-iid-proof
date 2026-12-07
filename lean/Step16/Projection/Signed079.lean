module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3467677/10000000), (6942653/5000000), (12208481/10000000)⟩],
    .empty⟩

theorem checked1106 : row1106.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(54247/156250), (13880089/10000000), (2459649/2000000)⟩],
    .empty⟩

theorem checked1107 : row1107.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171157/500000), (6825609/5000000), (1547403/1250000)⟩],
    .empty⟩

theorem checked1108 : row1108.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(337421/1000000), (6710591/5000000), (2490283/2000000)⟩],
    .empty⟩

theorem checked1109 : row1109.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(839057/2500000), (165423/125000), (12559671/10000000)⟩],
    .empty⟩

theorem checked1110 : row1110.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3306969/10000000), (1625241/1250000), (12614067/10000000)⟩],
    .empty⟩

theorem checked1111 : row1111.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(651529/2000000), (12769141/10000000), (3164943/2500000)⟩],
    .empty⟩

theorem checked1112 : row1112.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1623391/5000000), (6268017/5000000), (6348421/5000000)⟩],
    .empty⟩

theorem checked1113 : row1113.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(409013/1250000), (12337359/10000000), (12755171/10000000)⟩],
    .empty⟩

theorem checked1114 : row1114.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3282957/10000000), (12174869/10000000), (12853793/10000000)⟩],
    .empty⟩

theorem checked1115 : row1115.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1661751/5000000), (12052951/10000000), (6494067/5000000)⟩,
     ⟨(1955957/10000000), (1208767/2000000), (7241577/10000000)⟩],
    .empty⟩

theorem checked1116 : row1116.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3362493/10000000), (11927329/10000000), (13114389/10000000)⟩,
     ⟨(1975047/10000000), (5956923/10000000), (3637003/5000000)⟩],
    .empty⟩

theorem checked1117 : row1117.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1118 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1699919/5000000), (2949531/2500000), (13232481/10000000)⟩],
    .empty⟩

theorem checked1118 : row1118.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1119 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1692423/5000000), (583273/500000), (6564727/5000000)⟩],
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

end Sharp.Step16.Projection

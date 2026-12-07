module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1134327/5000000), (5972469/5000000), (9454593/10000000)⟩,
     ⟨(611653/5000000), (5855529/10000000), (4387/8000)⟩],
    .empty⟩

theorem checked224 : row224.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45709/200000), (2992673/2500000), (1903287/2000000)⟩,
     ⟨(122049/1000000), (1172289/2000000), (1106377/2000000)⟩],
    .empty⟩

theorem checked225 : row225.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(283849/1250000), (2972843/2500000), (2385863/2500000)⟩,
     ⟨(1213377/10000000), (232987/400000), (5574031/10000000)⟩],
    .empty⟩

theorem checked226 : row226.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2252949/10000000), (5897457/5000000), (9569271/10000000)⟩,
     ⟨(1205301/10000000), (5778229/10000000), (1403773/2500000)⟩],
    .empty⟩

theorem checked227 : row227.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2235121/10000000), (11698333/10000000), (4796943/5000000)⟩,
     ⟨(1197233/10000000), (2865797/5000000), (5655653/10000000)⟩],
    .empty⟩

theorem checked228 : row228.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1108769/5000000), (1450359/1250000), (4808651/5000000)⟩,
     ⟨(74327/625000), (2842679/5000000), (5685757/10000000)⟩],
    .empty⟩

theorem checked229 : row229.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(442251/2000000), (11540411/10000000), (60433/62500)⟩,
     ⟨(1197189/10000000), (5648941/10000000), (5727673/10000000)⟩],
    .empty⟩

theorem checked230 : row230.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2205943/10000000), (718237/625000), (4865847/5000000)⟩,
     ⟨(1206297/10000000), (561287/1000000), (5770577/10000000)⟩],
    .empty⟩

theorem checked231 : row231.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(88023/400000), (5721281/5000000), (1958607/2000000)⟩,
     ⟨(607721/5000000), (1394183/2500000), (5813007/10000000)⟩],
    .empty⟩

theorem checked232 : row232.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(439031/2000000), (11392729/10000000), (9853291/10000000)⟩,
     ⟨(979/8000), (5540533/10000000), (292319/500000)⟩],
    .empty⟩

theorem checked233 : row233.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2189689/10000000), (113423/100000), (9912451/10000000)⟩,
     ⟨(615371/5000000), (172009/312500), (586653/1000000)⟩],
    .empty⟩

theorem checked234 : row234.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row235 : ProjectionRecord :=
  ⟨.live,
    [⟨(2184179/10000000), (2822821/2500000), (9970507/10000000)⟩,
     ⟨(1237667/10000000), (683541/1250000), (5885989/10000000)⟩,
     ⟨(611891/5000000), (1072651/2000000), (5712459/10000000)⟩,
     ⟨(152949/1250000), (670187/1250000), (5709777/10000000)⟩,
     ⟨(122359/1000000), (536147/1000000), (5709739/10000000)⟩,
     ⟨(122359/1000000), (536147/1000000), (5709739/10000000)⟩,
     ⟨(122359/1000000), (536147/1000000), (5709739/10000000)⟩,
     ⟨(122359/1000000), (536147/1000000), (5709739/10000000)⟩],
    .live ⟨⟨(98071169411249999999/198071169431250000000), (100000000020000000001/199958935080000000000)⟩, ⟨(158456935545/160000000016), (9997946754/10000000001)⟩, ⟨(122359/1000000), (536147/1000000), (5709739/10000000)⟩⟩⟩

theorem checked235 : row235.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row236 : ProjectionRecord :=
  ⟨.live,
    [⟨(272329/1250000), (11239689/10000000), (10012269/10000000)⟩,
     ⟨(1241183/10000000), (5432321/10000000), (2936513/5000000)⟩,
     ⟨(1229543/10000000), (1332211/2500000), (2861219/5000000)⟩,
     ⟨(614691/5000000), (5327357/10000000), (2860077/5000000)⟩,
     ⟨(61469/500000), (665917/1250000), (5720121/10000000)⟩,
     ⟨(1229379/10000000), (665917/1250000), (5720121/10000000)⟩,
     ⟨(1229379/10000000), (1065467/2000000), (5720121/10000000)⟩,
     ⟨(1229379/10000000), (1065467/2000000), (5720121/10000000)⟩],
    .live ⟨⟨(97840144211249999999/197840144231250000000), (100000000020000000001/199727899480000000000)⟩, ⟨(158272115385/160000000016), (9986394974/10000000001)⟩, ⟨(1229379/10000000), (1065467/2000000), (5720121/10000000)⟩⟩⟩

theorem checked236 : row236.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row237 : ProjectionRecord :=
  ⟨.live,
    [⟨(43461/200000), (11187521/10000000), (4995737/5000000)⟩,
     ⟨(154947/1250000), (5395581/10000000), (5813923/10000000)⟩,
     ⟨(307871/2500000), (5293819/10000000), (569453/1000000)⟩,
     ⟨(307843/2500000), (5292737/10000000), (5692887/10000000)⟩,
     ⟨(1231371/10000000), (2646361/5000000), (88951/156250)⟩,
     ⟨(1231371/10000000), (2646361/5000000), (88951/156250)⟩,
     ⟨(1231371/10000000), (2646361/5000000), (88951/156250)⟩,
     ⟨(1231371/10000000), (2646361/5000000), (88951/156250)⟩],
    .live ⟨⟨(97621539131249999999/197621539151250000000), (100000000020000000001/199509284520000000000)⟩, ⟨(158097231321/160000000016), (9975464226/10000000001)⟩, ⟨(1231371/10000000), (2646361/5000000), (88951/156250)⟩⟩⟩

theorem checked237 : row237.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed016 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row224, checked224⟩
  | ⟨1, _⟩ => ⟨row225, checked225⟩
  | ⟨2, _⟩ => ⟨row226, checked226⟩
  | ⟨3, _⟩ => ⟨row227, checked227⟩
  | ⟨4, _⟩ => ⟨row228, checked228⟩
  | ⟨5, _⟩ => ⟨row229, checked229⟩
  | ⟨6, _⟩ => ⟨row230, checked230⟩
  | ⟨7, _⟩ => ⟨row231, checked231⟩
  | ⟨8, _⟩ => ⟨row232, checked232⟩
  | ⟨9, _⟩ => ⟨row233, checked233⟩
  | ⟨10, _⟩ => ⟨row234, checked234⟩
  | ⟨11, _⟩ => ⟨row235, checked235⟩
  | ⟨12, _⟩ => ⟨row236, checked236⟩
  | ⟨13, _⟩ => ⟨row237, checked237⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

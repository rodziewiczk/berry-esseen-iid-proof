module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1037159/1250000), (5000787/2500000), (8371951/5000000)⟩],
    .empty⟩

theorem checked4284 : row4284.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4182851/5000000), (1989711/1000000), (3441837/2000000)⟩],
    .empty⟩

theorem checked4285 : row4285.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2069871/2500000), (3889419/2000000), (17598017/10000000)⟩],
    .empty⟩

theorem checked4286 : row4286.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1643153/2000000), (19011191/10000000), (17960681/10000000)⟩],
    .empty⟩

theorem checked4287 : row4287.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2031271/2500000), (18555667/10000000), (18251297/10000000)⟩],
    .empty⟩

theorem checked4288 : row4288.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8205771/10000000), (18310849/10000000), (18719539/10000000)⟩],
    .empty⟩

theorem checked4289 : row4289.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8461021/10000000), (9071211/5000000), (2406767/1250000)⟩],
    .empty⟩

theorem checked4290 : row4290.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8702971/10000000), (17944659/10000000), (987187/500000)⟩],
    .empty⟩

theorem checked4291 : row4291.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8900631/10000000), (8847357/5000000), (5041181/2500000)⟩],
    .empty⟩

theorem checked4292 : row4292.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1823461/2000000), (17447861/10000000), (20567467/10000000)⟩,
     ⟨(2853779/5000000), (9561321/10000000), (12193311/10000000)⟩],
    .empty⟩

theorem checked4293 : row4293.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(928217/1000000), (1714777/1000000), (417947/200000)⟩,
     ⟨(286997/500000), (9316973/10000000), (12148323/10000000)⟩],
    .empty⟩

theorem checked4294 : row4294.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9428009/10000000), (16824139/10000000), (21180489/10000000)⟩,
     ⟨(2878829/5000000), (9063373/10000000), (377089/312500)⟩],
    .empty⟩

theorem checked4295 : row4295.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9553437/10000000), (2059773/1250000), (21416233/10000000)⟩,
     ⟨(2880149/5000000), (275051/312500), (149339/125000)⟩],
    .empty⟩

theorem checked4296 : row4296.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4812303/5000000), (1006953/625000), (336461/156250)⟩,
     ⟨(713599/1250000), (4264897/5000000), (91151/78125)⟩],
    .empty⟩

theorem checked4297 : row4297.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed306 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4284, checked4284⟩
  | ⟨1, _⟩ => ⟨row4285, checked4285⟩
  | ⟨2, _⟩ => ⟨row4286, checked4286⟩
  | ⟨3, _⟩ => ⟨row4287, checked4287⟩
  | ⟨4, _⟩ => ⟨row4288, checked4288⟩
  | ⟨5, _⟩ => ⟨row4289, checked4289⟩
  | ⟨6, _⟩ => ⟨row4290, checked4290⟩
  | ⟨7, _⟩ => ⟨row4291, checked4291⟩
  | ⟨8, _⟩ => ⟨row4292, checked4292⟩
  | ⟨9, _⟩ => ⟨row4293, checked4293⟩
  | ⟨10, _⟩ => ⟨row4294, checked4294⟩
  | ⟨11, _⟩ => ⟨row4295, checked4295⟩
  | ⟨12, _⟩ => ⟨row4296, checked4296⟩
  | ⟨13, _⟩ => ⟨row4297, checked4297⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

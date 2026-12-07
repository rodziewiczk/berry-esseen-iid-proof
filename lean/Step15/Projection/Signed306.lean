module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9834831/10000000), (2539259/1250000), (170757/100000)⟩],
    .empty⟩

theorem checked4284 : row4284.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(396937/400000), (20211147/10000000), (1754107/1000000)⟩],
    .empty⟩

theorem checked4285 : row4285.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2458073/2500000), (19764241/10000000), (8963867/5000000)⟩],
    .empty⟩

theorem checked4286 : row4286.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9772001/10000000), (19334899/10000000), (18291737/10000000)⟩],
    .empty⟩

theorem checked4287 : row4287.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9674301/10000000), (4720397/2500000), (18579379/10000000)⟩],
    .empty⟩

theorem checked4288 : row4288.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4881543/5000000), (18640393/10000000), (9523083/5000000)⟩],
    .empty⟩

theorem checked4289 : row4289.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10060871/10000000), (2309737/1250000), (19581609/10000000)⟩],
    .empty⟩

theorem checked4290 : row4290.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1034187/1000000), (18285047/10000000), (10035567/5000000)⟩,
     ⟨(3228833/5000000), (10300289/10000000), (3057507/2500000)⟩],
    .empty⟩

theorem checked4291 : row4291.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5283481/5000000), (1127297/625000), (20489003/10000000)⟩,
     ⟨(6632139/10000000), (10076857/10000000), (6265671/5000000)⟩],
    .empty⟩

theorem checked4292 : row4292.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5410451/5000000), (3559233/2000000), (1305827/625000)⟩,
     ⟨(6763927/10000000), (9847087/10000000), (508597/400000)⟩],
    .empty⟩

theorem checked4293 : row4293.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5504289/5000000), (8748909/5000000), (21220487/10000000)⟩,
     ⟨(6817769/10000000), (9603603/10000000), (12702951/10000000)⟩],
    .empty⟩

theorem checked4294 : row4294.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11174557/10000000), (858797/500000), (21501267/10000000)⟩,
     ⟨(1713681/2500000), (9349609/10000000), (12656237/10000000)⟩],
    .empty⟩

theorem checked4295 : row4295.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1131727/1000000), (16831721/10000000), (21734923/10000000)⟩,
     ⟨(3437097/5000000), (2271557/2500000), (12573301/10000000)⟩],
    .empty⟩

theorem checked4296 : row4296.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4297 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11398239/10000000), (4116619/2500000), (4370179/2000000)⟩,
     ⟨(3368317/5000000), (8809141/10000000), (6053939/5000000)⟩],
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

end Sharp.Step15.Projection

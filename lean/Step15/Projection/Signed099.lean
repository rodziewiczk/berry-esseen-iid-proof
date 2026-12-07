module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10119633/10000000), (481337/312500), (12983299/5000000)⟩],
    .empty⟩

theorem checked1386 : row1386.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2529547/2500000), (15341847/10000000), (25888127/10000000)⟩],
    .empty⟩

theorem checked1387 : row1387.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5037503/5000000), (3787309/2500000), (12885757/5000000)⟩],
    .empty⟩

theorem checked1388 : row1388.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10069721/10000000), (149977/100000), (205483/80000)⟩],
    .empty⟩

theorem checked1389 : row1389.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10062529/10000000), (14846489/10000000), (25595453/10000000)⟩],
    .empty⟩

theorem checked1390 : row1390.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(200539/200000), (14668639/10000000), (25479177/10000000)⟩],
    .empty⟩

theorem checked1391 : row1391.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10015979/10000000), (14518187/10000000), (12690971/5000000)⟩],
    .empty⟩

theorem checked1392 : row1392.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1245639/1250000), (223921/156250), (25248719/10000000)⟩],
    .empty⟩

theorem checked1393 : row1393.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(621901/625000), (2837467/2000000), (12572221/5000000)⟩],
    .empty⟩

theorem checked1394 : row1394.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9907897/10000000), (14018727/10000000), (5002923/2000000)⟩],
    .empty⟩

theorem checked1395 : row1395.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4944771/5000000), (13875831/10000000), (24903519/10000000)⟩],
    .empty⟩

theorem checked1396 : row1396.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9869387/10000000), (2746659/2000000), (4957817/2000000)⟩,
     ⟨(220737/312500), (4744309/5000000), (15188107/10000000)⟩],
    .empty⟩

theorem checked1397 : row1397.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9794813/10000000), (13566159/10000000), (3072979/1250000)⟩,
     ⟨(7032969/10000000), (1173159/1250000), (1883291/1250000)⟩],
    .empty⟩

theorem checked1398 : row1398.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1399 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1211287/1250000), (13424451/10000000), (24264237/10000000)⟩],
    .empty⟩

theorem checked1399 : row1399.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed099 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1386, checked1386⟩
  | ⟨1, _⟩ => ⟨row1387, checked1387⟩
  | ⟨2, _⟩ => ⟨row1388, checked1388⟩
  | ⟨3, _⟩ => ⟨row1389, checked1389⟩
  | ⟨4, _⟩ => ⟨row1390, checked1390⟩
  | ⟨5, _⟩ => ⟨row1391, checked1391⟩
  | ⟨6, _⟩ => ⟨row1392, checked1392⟩
  | ⟨7, _⟩ => ⟨row1393, checked1393⟩
  | ⟨8, _⟩ => ⟨row1394, checked1394⟩
  | ⟨9, _⟩ => ⟨row1395, checked1395⟩
  | ⟨10, _⟩ => ⟨row1396, checked1396⟩
  | ⟨11, _⟩ => ⟨row1397, checked1397⟩
  | ⟨12, _⟩ => ⟨row1398, checked1398⟩
  | ⟨13, _⟩ => ⟨row1399, checked1399⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

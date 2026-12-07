module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5402719/5000000), (10571097/5000000), (814797/500000)⟩],
    .empty⟩

theorem checked4760 : row4760.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row4761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1096877/1000000), (2648961/1250000), (8405899/5000000)⟩],
    .empty⟩

theorem checked4761 : row4761.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row4762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2188323/2000000), (10407453/5000000), (17301867/10000000)⟩],
    .empty⟩

theorem checked4762 : row4762.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row4763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11035271/10000000), (4142629/2000000), (4499237/2500000)⟩],
    .empty⟩

theorem checked4763 : row4763.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row4764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5545967/5000000), (20646597/10000000), (18703641/10000000)⟩],
    .empty⟩

theorem checked4764 : row4764.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row4765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1386737/1250000), (20523009/10000000), (19345799/10000000)⟩,
     ⟨(7233991/10000000), (2419851/2000000), (12221781/10000000)⟩],
    .empty⟩

theorem checked4765 : row4765.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row4766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1390387/1250000), (4079563/2000000), (9988701/5000000)⟩,
     ⟨(3739207/5000000), (5929777/5000000), (1594579/1250000)⟩],
    .empty⟩

theorem checked4766 : row4766.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row4767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11161403/10000000), (10109647/5000000), (20542809/10000000)⟩,
     ⟨(7735369/10000000), (5810679/5000000), (13269289/10000000)⟩],
    .empty⟩

theorem checked4767 : row4767.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row4768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11484991/10000000), (5008713/2500000), (5271717/2500000)⟩,
     ⟨(7957743/10000000), (456579/400000), (3416419/2500000)⟩],
    .empty⟩

theorem checked4768 : row4768.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row4769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1176233/1000000), (9900669/5000000), (21564597/10000000)⟩,
     ⟨(8176943/10000000), (11193083/10000000), (1753911/1250000)⟩],
    .empty⟩

theorem checked4769 : row4769.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row4770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(748691/625000), (780467/400000), (2196797/1000000)⟩,
     ⟨(1036747/1250000), (171167/156250), (884417/625000)⟩,
     ⟨(7843131/10000000), (414111/400000), (6429741/5000000)⟩],
    .empty⟩

theorem checked4770 : row4770.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row4771 : ProjectionRecord :=
  ⟨.live,
    [⟨(6107221/5000000), (4805579/2500000), (22349/10000)⟩,
     ⟨(8354793/10000000), (5355251/5000000), (14140673/10000000)⟩,
     ⟨(1958891/2500000), (1008133/1000000), (12690581/10000000)⟩,
     ⟨(19461/25000), (2000013/2000000), (1252917/1000000)⟩,
     ⟨(7779511/10000000), (999183/1000000), (782083/625000)⟩,
     ⟨(1555809/2000000), (1998207/2000000), (12511809/10000000)⟩,
     ⟨(7779/10000), (9990959/10000000), (781979/625000)⟩,
     ⟨(1944749/2500000), (1248869/1250000), (250233/200000)⟩],
    .live ⟨⟨(17963035422950325239/42616396104375000000), (24653360681424674761/55668054002500000000)⟩, ⟨(68186233767/79443441104), (22267221601/19860860276)⟩, ⟨(1944749/2500000), (1248869/1250000), (250233/200000)⟩⟩⟩

theorem checked4771 : row4771.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row4772 : ProjectionRecord :=
  ⟨.live,
    [⟨(621703/500000), (18912517/10000000), (2268557/1000000)⟩,
     ⟨(414669/500000), (10457857/10000000), (6925843/5000000)⟩,
     ⟨(3898643/5000000), (9787697/10000000), (6220949/5000000)⟩,
     ⟨(7746537/10000000), (194229/200000), (6140699/5000000)⟩,
     ⟨(7741517/10000000), (970349/1000000), (6132563/5000000)⟩,
     ⟨(3870511/5000000), (1212837/1250000), (12263513/10000000)⟩,
     ⟨(7740973/10000000), (4851309/5000000), (6131677/5000000)⟩,
     ⟨(967621/1250000), (970261/1000000), (6131669/5000000)⟩],
    .live ⟨⟨(17533278082950325239/42186638764375000000), (24653360681424674761/55236594512500000000)⟩, ⟨(67498622023/79443441104), (22094637805/19860860276)⟩, ⟨(967621/1250000), (970261/1000000), (6131669/5000000)⟩⟩⟩

theorem checked4772 : row4772.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row4773 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12585541/10000000), (3709751/2000000), (1147253/500000)⟩,
     ⟨(8072503/10000000), (10160389/10000000), (13273537/10000000)⟩],
    .empty⟩

theorem checked4773 : row4773.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed340 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4760, checked4760⟩
  | ⟨1, _⟩ => ⟨row4761, checked4761⟩
  | ⟨2, _⟩ => ⟨row4762, checked4762⟩
  | ⟨3, _⟩ => ⟨row4763, checked4763⟩
  | ⟨4, _⟩ => ⟨row4764, checked4764⟩
  | ⟨5, _⟩ => ⟨row4765, checked4765⟩
  | ⟨6, _⟩ => ⟨row4766, checked4766⟩
  | ⟨7, _⟩ => ⟨row4767, checked4767⟩
  | ⟨8, _⟩ => ⟨row4768, checked4768⟩
  | ⟨9, _⟩ => ⟨row4769, checked4769⟩
  | ⟨10, _⟩ => ⟨row4770, checked4770⟩
  | ⟨11, _⟩ => ⟨row4771, checked4771⟩
  | ⟨12, _⟩ => ⟨row4772, checked4772⟩
  | ⟨13, _⟩ => ⟨row4773, checked4773⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

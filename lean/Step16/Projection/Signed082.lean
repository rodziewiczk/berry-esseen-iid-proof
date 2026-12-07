module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4078473/10000000), (3735909/2500000), (2833747/2500000)⟩,
     ⟨(1207547/5000000), (64371/80000), (51737/78125)⟩],
    .empty⟩

theorem checked1148 : row1148.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row1149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4057811/10000000), (14836997/10000000), (5714783/5000000)⟩,
     ⟨(2403907/10000000), (1602869/2000000), (1350347/2000000)⟩],
    .empty⟩

theorem checked1149 : row1149.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row1150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4014273/10000000), (14630627/10000000), (11526003/10000000)⟩,
     ⟨(476659/2000000), (49371/62500), (6882099/10000000)⟩],
    .empty⟩

theorem checked1150 : row1150.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row1151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4029139/10000000), (3638447/2500000), (11732033/10000000)⟩,
     ⟨(1192083/5000000), (7811249/10000000), (881771/1250000)⟩],
    .empty⟩

theorem checked1151 : row1151.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row1152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4013853/10000000), (14457181/10000000), (11908099/10000000)⟩,
     ⟨(1192347/5000000), (771941/1000000), (7218633/10000000)⟩],
    .empty⟩

theorem checked1152 : row1152.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row1153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3997677/10000000), (2871269/2000000), (6042851/5000000)⟩,
     ⟨(2386057/10000000), (305091/400000), (3689977/5000000)⟩],
    .empty⟩

theorem checked1153 : row1153.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row1154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(159227/400000), (2850271/2000000), (6128529/5000000)⟩,
     ⟨(298359/1250000), (941631/1250000), (7507901/10000000)⟩],
    .empty⟩

theorem checked1154 : row1154.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row1155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3962913/10000000), (3535571/2500000), (2484401/2000000)⟩,
     ⟨(2405893/10000000), (7437783/10000000), (7604959/10000000)⟩],
    .empty⟩

theorem checked1155 : row1155.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row1156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3944461/10000000), (14029213/10000000), (3145097/2500000)⟩,
     ⟨(1217741/5000000), (3670793/5000000), (1924771/2500000)⟩],
    .empty⟩

theorem checked1156 : row1156.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row1157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3925389/10000000), (6956111/5000000), (1273207/1000000)⟩,
     ⟨(1230063/5000000), (90557/125000), (242453/312500)⟩],
    .empty⟩

theorem checked1157 : row1157.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row1158 : ProjectionRecord :=
  ⟨.live,
    [⟨(1964071/5000000), (13820001/10000000), (12906371/10000000)⟩,
     ⟨(1239719/5000000), (7149109/10000000), (1946009/2500000)⟩,
     ⟨(1219739/5000000), (6956411/10000000), (7466569/10000000)⟩,
     ⟨(2438489/10000000), (3475201/5000000), (7457641/10000000)⟩,
     ⟨(38101/156250), (3475123/5000000), (3728707/5000000)⟩,
     ⟨(38101/156250), (3475121/5000000), (58261/78125)⟩,
     ⟨(38101/156250), (3475121/5000000), (58261/78125)⟩,
     ⟨(38101/156250), (3475121/5000000), (58261/78125)⟩],
    .live ⟨⟨(902953406247374439/1901902844312500000), (998949438065125561/2062650519725000000)⟩, ⟨(30430445509/31983186592), (82506020789/79957966480)⟩, ⟨(38101/156250), (3475121/5000000), (58261/78125)⟩⟩⟩

theorem checked1158 : row1158.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row1159 : ProjectionRecord :=
  ⟨.live,
    [⟨(781611/2000000), (3423879/2500000), (13044109/10000000)⟩,
     ⟨(1248651/5000000), (7050711/10000000), (7800737/10000000)⟩,
     ⟨(1228459/5000000), (6864951/10000000), (7485937/10000000)⟩,
     ⟨(2455879/10000000), (6858979/10000000), (3738393/5000000)⟩,
     ⟨(613963/2500000), (6858819/10000000), (116821/156250)⟩,
     ⟨(613963/2500000), (3429407/5000000), (3738269/5000000)⟩,
     ⟨(613963/2500000), (3429407/5000000), (3738269/5000000)⟩,
     ⟨(613963/2500000), (3429407/5000000), (3738269/5000000)⟩],
    .live ⟨⟨(896711595847374439/1895661033912500000), (998949438065125561/2056404590325000000)⟩, ⟨(151652882713/159915932960), (82256183613/79957966480)⟩, ⟨(613963/2500000), (3429407/5000000), (3738269/5000000)⟩⟩⟩

theorem checked1159 : row1159.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row1160 : ProjectionRecord :=
  ⟨.live,
    [⟨(3865209/10000000), (13538621/10000000), (3286419/2500000)⟩,
     ⟨(2512031/10000000), (6949547/10000000), (3899287/5000000)⟩,
     ⟨(2473567/10000000), (677259/1000000), (7500593/10000000)⟩,
     ⟨(123627/500000), (6766971/10000000), (7491729/10000000)⟩,
     ⟨(2472513/10000000), (1353363/2000000), (3745743/5000000)⟩,
     ⟨(38633/156250), (6766811/10000000), (187287/250000)⟩,
     ⟨(38633/156250), (676681/1000000), (187287/250000)⟩,
     ⟨(38633/156250), (676681/1000000), (187287/250000)⟩],
    .live ⟨⟨(890474591047374439/1889424029112500000), (998949438065125561/2050163444125000000)⟩, ⟨(151153922329/159915932960), (16401307553/15991593296)⟩, ⟨(38633/156250), (676681/1000000), (187287/250000)⟩⟩⟩

theorem checked1160 : row1160.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row1161 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3844423/10000000), (13406857/10000000), (13189539/10000000)⟩,
     ⟨(1252961/5000000), (3424539/5000000), (767379/1000000)⟩],
    .empty⟩

theorem checked1161 : row1161.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed082 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1148, checked1148⟩
  | ⟨1, _⟩ => ⟨row1149, checked1149⟩
  | ⟨2, _⟩ => ⟨row1150, checked1150⟩
  | ⟨3, _⟩ => ⟨row1151, checked1151⟩
  | ⟨4, _⟩ => ⟨row1152, checked1152⟩
  | ⟨5, _⟩ => ⟨row1153, checked1153⟩
  | ⟨6, _⟩ => ⟨row1154, checked1154⟩
  | ⟨7, _⟩ => ⟨row1155, checked1155⟩
  | ⟨8, _⟩ => ⟨row1156, checked1156⟩
  | ⟨9, _⟩ => ⟨row1157, checked1157⟩
  | ⟨10, _⟩ => ⟨row1158, checked1158⟩
  | ⟨11, _⟩ => ⟨row1159, checked1159⟩
  | ⟨12, _⟩ => ⟨row1160, checked1160⟩
  | ⟨13, _⟩ => ⟨row1161, checked1161⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

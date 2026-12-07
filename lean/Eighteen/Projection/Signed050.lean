module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2931739/10000000), (13706849/10000000), (10223989/10000000)⟩,
     ⟨(428623/2500000), (7177033/10000000), (6089113/10000000)⟩],
    .empty⟩

theorem checked700 : row700.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2921851/10000000), (13637791/10000000), (5144269/5000000)⟩,
     ⟨(42747/250000), (1789807/2500000), (1544203/2500000)⟩],
    .empty⟩

theorem checked701 : row701.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(727857/2500000), (13547179/10000000), (1300141/1250000)⟩,
     ⟨(1713903/10000000), (7120459/10000000), (3145197/5000000)⟩],
    .empty⟩

theorem checked702 : row702.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(580397/2000000), (1684269/1250000), (2631047/2500000)⟩,
     ⟨(171521/1000000), (1412039/2000000), (6403583/10000000)⟩],
    .empty⟩

theorem checked703 : row703.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(723049/2500000), (3349743/2500000), (10644271/10000000)⟩,
     ⟨(858047/5000000), (3497689/5000000), (6514917/10000000)⟩],
    .empty⟩

theorem checked704 : row704.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1441041/5000000), (13321669/10000000), (2152261/2000000)⟩,
     ⟨(1717079/10000000), (3465023/5000000), (6624333/10000000)⟩],
    .empty⟩

theorem checked705 : row705.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2871663/10000000), (13242273/10000000), (5437613/5000000)⟩,
     ⟨(214773/1250000), (1716059/2500000), (1675987/2500000)⟩],
    .empty⟩

theorem checked706 : row706.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2882411/10000000), (13195347/10000000), (5510807/5000000)⟩,
     ⟨(859821/5000000), (340011/500000), (6777709/10000000)⟩],
    .empty⟩

theorem checked707 : row707.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(57429/200000), (6555967/5000000), (11128957/10000000)⟩,
     ⟨(13843/80000), (1346711/2000000), (3423133/5000000)⟩],
    .empty⟩

theorem checked708 : row708.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(715063/2500000), (13026529/10000000), (11233013/10000000)⟩,
     ⟨(1744957/10000000), (6666531/10000000), (431021/625000)⟩,
     ⟨(172503/1000000), (814973/1250000), (1334283/2000000)⟩],
    .empty⟩

theorem checked709 : row709.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row710 : ProjectionRecord :=
  ⟨.live,
    [⟨(71221/250000), (6469583/5000000), (11334721/10000000)⟩,
     ⟨(8783/50000), (1319837/2000000), (1384001/2000000)⟩,
     ⟨(1736413/10000000), (1614127/2500000), (1339309/2000000)⟩,
     ⟨(1736071/10000000), (3226753/5000000), (6692257/10000000)⟩,
     ⟨(347213/2000000), (1613363/2500000), (3346091/5000000)⟩,
     ⟨(347213/2000000), (6453451/10000000), (6692181/10000000)⟩,
     ⟨(347213/2000000), (6453451/10000000), (6692181/10000000)⟩,
     ⟨(347213/2000000), (6453451/10000000), (6692181/10000000)⟩],
    .live ⟨⟨(917605056750709999/1916895184775000000), (999290128024290001/2049223359350000000)⟩, ⟨(76675807391/79971600080), (40984467187/39985800040)⟩, ⟨(347213/2000000), (6453451/10000000), (6692181/10000000)⟩⟩⟩

theorem checked710 : row710.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row711 : ProjectionRecord :=
  ⟨.live,
    [⟨(1418619/5000000), (12849881/10000000), (2859143/2500000)⟩,
     ⟨(1767981/10000000), (6531557/10000000), (6941537/10000000)⟩,
     ⟨(349513/2000000), (6392929/10000000), (6719663/10000000)⟩,
     ⟨(1747207/10000000), (3194967/5000000), (6715281/10000000)⟩,
     ⟨(1747201/10000000), (6389879/10000000), (3357601/5000000)⟩,
     ⟨(1747201/10000000), (3194939/5000000), (4197/6250)⟩,
     ⟨(1747201/10000000), (3194939/5000000), (4197/6250)⟩,
     ⟨(1747201/10000000), (3194939/5000000), (4197/6250)⟩],
    .live ⟨⟨(913336734750709999/1912626862775000000), (999290128024290001/2044953132350000000)⟩, ⟨(76505074511/79971600080), (40899062647/39985800040)⟩, ⟨(1747201/10000000), (3194939/5000000), (4197/6250)⟩⟩⟩

theorem checked711 : row711.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row712 : ProjectionRecord :=
  ⟨.live,
    [⟨(2825471/10000000), (1594839/1250000), (11534831/10000000)⟩,
     ⟨(222117/1250000), (1615921/2500000), (433911/625000)⟩,
     ⟨(1758439/10000000), (3164397/5000000), (1348063/2000000)⟩,
     ⟨(219763/1250000), (6326091/10000000), (6736279/10000000)⟩,
     ⟨(879049/5000000), (158151/250000), (1684051/2500000)⟩,
     ⟨(879049/5000000), (6326039/10000000), (6736203/10000000)⟩,
     ⟨(879049/5000000), (6326039/10000000), (6736203/10000000)⟩,
     ⟨(879049/5000000), (6326039/10000000), (6736203/10000000)⟩],
    .live ⟨⟨(909067260350709999/1908357388375000000), (999290128024290001/2040681744350000000)⟩, ⟨(15266859107/15994320016), (40813634887/39985800040)⟩, ⟨(879049/5000000), (6326039/10000000), (6736203/10000000)⟩⟩⟩

theorem checked712 : row712.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row713 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2813563/10000000), (2533139/2000000), (11559899/10000000)⟩,
     ⟨(177549/1000000), (6394319/10000000), (2144/3125)⟩,
     ⟨(1764523/10000000), (626313/1000000), (335933/500000)⟩],
    .empty⟩

theorem checked713 : row713.check Seed.band01.val.rho (Seed.band01.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed050 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row700, checked700⟩
  | ⟨1, _⟩ => ⟨row701, checked701⟩
  | ⟨2, _⟩ => ⟨row702, checked702⟩
  | ⟨3, _⟩ => ⟨row703, checked703⟩
  | ⟨4, _⟩ => ⟨row704, checked704⟩
  | ⟨5, _⟩ => ⟨row705, checked705⟩
  | ⟨6, _⟩ => ⟨row706, checked706⟩
  | ⟨7, _⟩ => ⟨row707, checked707⟩
  | ⟨8, _⟩ => ⟨row708, checked708⟩
  | ⟨9, _⟩ => ⟨row709, checked709⟩
  | ⟨10, _⟩ => ⟨row710, checked710⟩
  | ⟨11, _⟩ => ⟨row711, checked711⟩
  | ⟨12, _⟩ => ⟨row712, checked712⟩
  | ⟨13, _⟩ => ⟨row713, checked713⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

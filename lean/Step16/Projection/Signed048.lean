module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1501029/5000000), (1643143/1250000), (5337949/5000000)⟩],
    .empty⟩

theorem checked672 : row672.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1501979/5000000), (13141991/10000000), (10732489/10000000)⟩],
    .empty⟩

theorem checked673 : row673.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2968671/10000000), (1621727/1250000), (5392537/5000000)⟩],
    .empty⟩

theorem checked674 : row674.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1466649/5000000), (800313/625000), (5416819/5000000)⟩],
    .empty⟩

theorem checked675 : row675.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(362237/1250000), (12635741/10000000), (10878171/10000000)⟩,
     ⟨(1585831/10000000), (158913/250000), (780193/1250000)⟩],
    .empty⟩

theorem checked676 : row676.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(572519/2000000), (12466547/10000000), (2729667/2500000)⟩,
     ⟨(1571937/10000000), (6251609/10000000), (3155647/5000000)⟩],
    .empty⟩

theorem checked677 : row677.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(284103/1000000), (1540737/1250000), (171567/156250)⟩,
     ⟨(316479/2000000), (617083/1000000), (1273513/2000000)⟩],
    .empty⟩

theorem checked678 : row678.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2830241/10000000), (1224237/1000000), (11095199/10000000)⟩,
     ⟨(800703/5000000), (3052539/5000000), (6440523/10000000)⟩],
    .empty⟩

theorem checked679 : row679.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(140961/500000), (486273/400000), (2241261/2000000)⟩,
     ⟨(324097/2000000), (6038989/10000000), (3255927/5000000)⟩],
    .empty⟩

theorem checked680 : row680.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(561599/2000000), (6034651/5000000), (11313551/10000000)⟩,
     ⟨(204461/1250000), (46661/78125), (6551933/10000000)⟩],
    .empty⟩

theorem checked681 : row681.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(559319/2000000), (11979839/10000000), (1427111/1250000)⟩,
     ⟨(1649153/10000000), (2952989/5000000), (3289347/5000000)⟩],
    .empty⟩

theorem checked682 : row682.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(348131/1250000), (74303/62500), (719767/625000)⟩,
     ⟨(415573/2500000), (2919571/5000000), (1320631/2000000)⟩],
    .empty⟩

theorem checked683 : row683.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(554677/2000000), (2948817/2500000), (11611659/10000000)⟩,
     ⟨(837547/5000000), (1154429/2000000), (6625319/10000000)⟩],
    .empty⟩

theorem checked684 : row684.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(690409/2500000), (1462531/1250000), (1155507/1000000)⟩,
     ⟨(836209/5000000), (5705027/10000000), (163431/250000)⟩],
    .empty⟩

theorem checked685 : row685.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed048 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row672, checked672⟩
  | ⟨1, _⟩ => ⟨row673, checked673⟩
  | ⟨2, _⟩ => ⟨row674, checked674⟩
  | ⟨3, _⟩ => ⟨row675, checked675⟩
  | ⟨4, _⟩ => ⟨row676, checked676⟩
  | ⟨5, _⟩ => ⟨row677, checked677⟩
  | ⟨6, _⟩ => ⟨row678, checked678⟩
  | ⟨7, _⟩ => ⟨row679, checked679⟩
  | ⟨8, _⟩ => ⟨row680, checked680⟩
  | ⟨9, _⟩ => ⟨row681, checked681⟩
  | ⟨10, _⟩ => ⟨row682, checked682⟩
  | ⟨11, _⟩ => ⟨row683, checked683⟩
  | ⟨12, _⟩ => ⟨row684, checked684⟩
  | ⟨13, _⟩ => ⟨row685, checked685⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

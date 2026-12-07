module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(344277/1250000), (13025559/10000000), (10552303/10000000)⟩],
    .empty⟩

theorem checked672 : row672.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1378009/5000000), (2604573/2000000), (663091/625000)⟩],
    .empty⟩

theorem checked673 : row673.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(340361/1250000), (2570889/2000000), (5331297/5000000)⟩],
    .empty⟩

theorem checked674 : row674.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2689681/10000000), (12685383/10000000), (1338963/1250000)⟩],
    .empty⟩

theorem checked675 : row675.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2656447/10000000), (12515851/10000000), (10756771/10000000)⟩],
    .empty⟩

theorem checked676 : row676.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(262331/1000000), (6173193/5000000), (337431/312500)⟩],
    .empty⟩

theorem checked677 : row677.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2603031/10000000), (1525699/1250000), (10859209/10000000)⟩,
     ⟨(727363/5000000), (6091533/10000000), (784143/1250000)⟩],
    .empty⟩

theorem checked678 : row678.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296427/5000000), (3030441/2500000), (68561/62500)⟩,
     ⟨(294467/2000000), (6026169/10000000), (1269207/2000000)⟩],
    .empty⟩

theorem checked679 : row679.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(129123/500000), (2407183/2000000), (5540703/5000000)⟩,
     ⟨(1490013/10000000), (1192097/2000000), (3208661/5000000)⟩],
    .empty⟩

theorem checked680 : row680.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(823/3200), (2987021/2500000), (1398647/1250000)⟩,
     ⟨(47003/312500), (235781/400000), (6457253/10000000)⟩],
    .empty⟩

theorem checked681 : row681.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2561127/10000000), (1482289/1250000), (564651/500000)⟩,
     ⟨(303313/2000000), (5828331/10000000), (648383/1000000)⟩],
    .empty⟩

theorem checked682 : row682.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1275121/5000000), (11766643/10000000), (5696447/5000000)⟩,
     ⟨(764367/5000000), (2880973/5000000), (1301623/2000000)⟩],
    .empty⟩

theorem checked683 : row683.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2539249/10000000), (11673119/10000000), (11488753/10000000)⟩,
     ⟨(770297/5000000), (1139083/2000000), (6530111/10000000)⟩],
    .empty⟩

theorem checked684 : row684.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101127/400000), (11577787/10000000), (714501/625000)⟩,
     ⟨(308059/2000000), (5628779/10000000), (6459247/10000000)⟩],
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

end Sharp.Seventeen.Projection

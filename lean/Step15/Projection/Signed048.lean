module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3302643/10000000), (2658267/2000000), (1353359/1250000)⟩],
    .empty⟩

theorem checked672 : row672.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(826163/2500000), (13287629/10000000), (2720697/2500000)⟩,
     ⟨(1797053/10000000), (1684541/2500000), (3063997/5000000)⟩],
    .empty⟩

theorem checked673 : row673.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(653381/2000000), (6559873/5000000), (2733677/2500000)⟩,
     ⟨(444849/2500000), (3328483/5000000), (775911/1250000)⟩],
    .empty⟩

theorem checked674 : row674.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1614533/5000000), (12951243/10000000), (10983613/10000000)⟩,
     ⟨(880037/5000000), (3281417/5000000), (785593/1250000)⟩],
    .empty⟩

theorem checked675 : row675.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(398899/1250000), (1278229/1000000), (11029577/10000000)⟩,
     ⟨(869687/5000000), (6456767/10000000), (3180159/5000000)⟩],
    .empty⟩

theorem checked676 : row676.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3153423/10000000), (630671/500000), (5535659/5000000)⟩,
     ⟨(1726581/10000000), (793909/1250000), (6429689/10000000)⟩],
    .empty⟩

theorem checked677 : row677.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3130399/10000000), (1247293/1000000), (2226823/2000000)⟩,
     ⟨(43451/250000), (250797/400000), (3242913/5000000)⟩],
    .empty⟩

theorem checked678 : row678.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(77973/250000), (12389759/10000000), (11248357/10000000)⟩,
     ⟨(1758713/10000000), (1550927/2500000), (6558849/10000000)⟩],
    .empty⟩

theorem checked679 : row679.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(388399/1250000), (3076143/2500000), (2839703/2500000)⟩,
     ⟨(222431/1250000), (3068567/5000000), (331511/500000)⟩],
    .empty⟩

theorem checked680 : row680.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(773811/2500000), (12217409/10000000), (11465427/10000000)⟩,
     ⟨(1795981/10000000), (6070249/10000000), (1667619/2500000)⟩],
    .empty⟩

theorem checked681 : row681.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(770777/2500000), (12128311/10000000), (5784077/5000000)⟩,
     ⟨(1810627/10000000), (750387/1250000), (837183/1250000)⟩],
    .empty⟩

theorem checked682 : row682.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1535407/5000000), (12037317/10000000), (2916737/2500000)⟩,
     ⟨(1824917/10000000), (2967859/5000000), (210067/312500)⟩],
    .empty⟩

theorem checked683 : row683.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1529197/5000000), (1493059/1250000), (2352353/2000000)⟩,
     ⟨(919419/5000000), (9169/15625), (6744519/10000000)⟩],
    .empty⟩

theorem checked684 : row684.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row685 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1522941/5000000), (5924909/5000000), (2926337/2500000)⟩,
     ⟨(1832757/10000000), (5800463/10000000), (103671/156250)⟩],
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

end Sharp.Step15.Projection

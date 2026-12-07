module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8652089/10000000), (19176493/10000000), (5062299/2500000)⟩],
    .empty⟩

theorem checked3780 : row3780.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(138423/156250), (19033499/10000000), (82111/40000)⟩],
    .empty⟩

theorem checked3781 : row3781.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(180219/200000), (9257959/5000000), (10359869/5000000)⟩],
    .empty⟩

theorem checked3782 : row3782.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(367409/400000), (4505841/2500000), (5222629/2500000)⟩],
    .empty⟩

theorem checked3783 : row3783.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4651797/5000000), (2186673/1250000), (10491017/5000000)⟩],
    .empty⟩

theorem checked3784 : row3784.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(940271/1000000), (8479359/5000000), (21026159/10000000)⟩],
    .empty⟩

theorem checked3785 : row3785.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2370343/2500000), (8210171/5000000), (10512339/5000000)⟩],
    .empty⟩

theorem checked3786 : row3786.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9538691/10000000), (3175847/2000000), (20979411/10000000)⟩],
    .empty⟩

theorem checked3787 : row3787.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9574187/10000000), (15341393/10000000), (20892387/10000000)⟩],
    .empty⟩

theorem checked3788 : row3788.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2419171/2500000), (14933883/10000000), (20931911/10000000)⟩],
    .empty⟩

theorem checked3789 : row3789.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9767717/10000000), (14610821/10000000), (4222747/2000000)⟩,
     ⟨(1090033/2000000), (2028581/2500000), (2367941/2000000)⟩],
    .empty⟩

theorem checked3790 : row3790.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9834091/10000000), (1427253/1000000), (10625501/5000000)⟩,
     ⟨(5469639/10000000), (1573/2000), (11761611/10000000)⟩],
    .empty⟩

theorem checked3791 : row3791.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1976523/2000000), (13921127/10000000), (2668591/1250000)⟩,
     ⟨(5476533/10000000), (7612023/10000000), (5826147/5000000)⟩],
    .empty⟩

theorem checked3792 : row3792.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3793 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9735077/10000000), (6776053/5000000), (21071649/10000000)⟩],
    .empty⟩

theorem checked3793 : row3793.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed270 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3780, checked3780⟩
  | ⟨1, _⟩ => ⟨row3781, checked3781⟩
  | ⟨2, _⟩ => ⟨row3782, checked3782⟩
  | ⟨3, _⟩ => ⟨row3783, checked3783⟩
  | ⟨4, _⟩ => ⟨row3784, checked3784⟩
  | ⟨5, _⟩ => ⟨row3785, checked3785⟩
  | ⟨6, _⟩ => ⟨row3786, checked3786⟩
  | ⟨7, _⟩ => ⟨row3787, checked3787⟩
  | ⟨8, _⟩ => ⟨row3788, checked3788⟩
  | ⟨9, _⟩ => ⟨row3789, checked3789⟩
  | ⟨10, _⟩ => ⟨row3790, checked3790⟩
  | ⟨11, _⟩ => ⟨row3791, checked3791⟩
  | ⟨12, _⟩ => ⟨row3792, checked3792⟩
  | ⟨13, _⟩ => ⟨row3793, checked3793⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6797837/10000000), (18873311/10000000), (397883/200000)⟩],
    .empty⟩

theorem checked3780 : row3780.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6959081/10000000), (9288151/5000000), (20163667/10000000)⟩],
    .empty⟩

theorem checked3781 : row3781.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(283303/400000), (9030101/5000000), (318019/156250)⟩],
    .empty⟩

theorem checked3782 : row3782.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7218259/10000000), (4391019/2500000), (5128883/2500000)⟩],
    .empty⟩

theorem checked3783 : row3783.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3655263/5000000), (17035023/10000000), (20596723/10000000)⟩],
    .empty⟩

theorem checked3784 : row3784.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7384177/10000000), (8250453/5000000), (1031223/500000)⟩],
    .empty⟩

theorem checked3785 : row3785.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7440243/10000000), (3192587/2000000), (2060579/1000000)⟩],
    .empty⟩

theorem checked3786 : row3786.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(74781/100000), (15422117/10000000), (20542621/10000000)⟩],
    .empty⟩

theorem checked3787 : row3787.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7471451/10000000), (14857547/10000000), (10206897/5000000)⟩],
    .empty⟩

theorem checked3788 : row3788.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1508993/2000000), (14461333/10000000), (4086657/2000000)⟩],
    .empty⟩

theorem checked3789 : row3789.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1903559/2500000), (14145669/10000000), (20595769/10000000)⟩],
    .empty⟩

theorem checked3790 : row3790.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7664169/10000000), (2762237/2000000), (10356849/5000000)⟩],
    .empty⟩

theorem checked3791 : row3791.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(481087/625000), (13462293/10000000), (5197391/2500000)⟩],
    .empty⟩

theorem checked3792 : row3792.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3805377/5000000), (13097413/10000000), (10291471/5000000)⟩],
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

end Sharp.Eighteen.Projection

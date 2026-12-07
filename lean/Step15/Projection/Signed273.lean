module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8521269/10000000), (19417093/10000000), (4248531/2500000)⟩],
    .empty⟩

theorem checked3822 : row3822.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8533763/10000000), (2403099/1250000), (8687977/5000000)⟩],
    .empty⟩

theorem checked3823 : row3823.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8482701/10000000), (18815493/10000000), (354871/200000)⟩],
    .empty⟩

theorem checked3824 : row3824.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8388109/10000000), (9183981/5000000), (18032867/10000000)⟩],
    .empty⟩

theorem checked3825 : row3825.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4182687/5000000), (2238709/1250000), (1142023/625000)⟩],
    .empty⟩

theorem checked3826 : row3826.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4246271/5000000), (435813/250000), (922269/500000)⟩],
    .empty⟩

theorem checked3827 : row3827.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2184073/2500000), (8590733/5000000), (1176841/625000)⟩],
    .empty⟩

theorem checked3828 : row3828.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(449321/500000), (424863/250000), (3855047/2000000)⟩],
    .empty⟩

theorem checked3829 : row3829.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4590127/5000000), (4187763/2500000), (19649761/10000000)⟩,
     ⟨(5444161/10000000), (9136319/10000000), (1158309/1000000)⟩],
    .empty⟩

theorem checked3830 : row3830.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1871771/2000000), (16485549/10000000), (999219/500000)⟩,
     ⟨(137951/250000), (4456987/5000000), (11650351/10000000)⟩],
    .empty⟩

theorem checked3831 : row3831.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4760291/5000000), (16198917/10000000), (4055661/2000000)⟩,
     ⟨(5561061/10000000), (8683537/10000000), (11635291/10000000)⟩],
    .empty⟩

theorem checked3832 : row3832.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2416007/2500000), (15892153/10000000), (20530909/10000000)⟩,
     ⟨(559177/1000000), (8445941/10000000), (5794957/5000000)⟩],
    .empty⟩

theorem checked3833 : row3833.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4894009/5000000), (3113271/2000000), (20741701/10000000)⟩,
     ⟨(5609719/10000000), (4101099/5000000), (1439123/1250000)⟩],
    .empty⟩

theorem checked3834 : row3834.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9793443/10000000), (3796987/2500000), (20768897/10000000)⟩,
     ⟨(554039/1000000), (7940979/10000000), (2239937/2000000)⟩],
    .empty⟩

theorem checked3835 : row3835.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed273 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3822, checked3822⟩
  | ⟨1, _⟩ => ⟨row3823, checked3823⟩
  | ⟨2, _⟩ => ⟨row3824, checked3824⟩
  | ⟨3, _⟩ => ⟨row3825, checked3825⟩
  | ⟨4, _⟩ => ⟨row3826, checked3826⟩
  | ⟨5, _⟩ => ⟨row3827, checked3827⟩
  | ⟨6, _⟩ => ⟨row3828, checked3828⟩
  | ⟨7, _⟩ => ⟨row3829, checked3829⟩
  | ⟨8, _⟩ => ⟨row3830, checked3830⟩
  | ⟨9, _⟩ => ⟨row3831, checked3831⟩
  | ⟨10, _⟩ => ⟨row3832, checked3832⟩
  | ⟨11, _⟩ => ⟨row3833, checked3833⟩
  | ⟨12, _⟩ => ⟨row3834, checked3834⟩
  | ⟨13, _⟩ => ⟨row3835, checked3835⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

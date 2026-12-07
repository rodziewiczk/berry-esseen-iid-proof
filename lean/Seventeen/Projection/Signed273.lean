module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7157409/10000000), (9541547/5000000), (16638673/10000000)⟩],
    .empty⟩

theorem checked3822 : row3822.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3583081/5000000), (3779613/2000000), (17010753/10000000)⟩],
    .empty⟩

theorem checked3823 : row3823.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1416421/2000000), (738199/400000), (17336219/10000000)⟩],
    .empty⟩

theorem checked3824 : row3824.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3510703/5000000), (18029721/10000000), (17640527/10000000)⟩],
    .empty⟩

theorem checked3825 : row3825.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6951797/10000000), (17541459/10000000), (4460417/2500000)⟩],
    .empty⟩

theorem checked3826 : row3826.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885779/1250000), (267051/156250), (18032117/10000000)⟩],
    .empty⟩

theorem checked3827 : row3827.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3644081/5000000), (16835879/10000000), (143758/78125)⟩],
    .empty⟩

theorem checked3828 : row3828.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3730903/5000000), (16613137/10000000), (18800397/10000000)⟩],
    .empty⟩

theorem checked3829 : row3829.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1905803/2500000), (16367503/10000000), (598741/312500)⟩],
    .empty⟩

theorem checked3830 : row3830.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7770791/10000000), (8049907/5000000), (9739023/5000000)⟩],
    .empty⟩

theorem checked3831 : row3831.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(123487/156250), (15811003/10000000), (9877327/5000000)⟩,
     ⟨(4629019/10000000), (168089/200000), (2750329/2500000)⟩],
    .empty⟩

theorem checked3832 : row3832.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8019179/10000000), (15502097/10000000), (9994473/5000000)⟩,
     ⟨(4648017/10000000), (1020877/1250000), (1366927/1250000)⟩],
    .empty⟩

theorem checked3833 : row3833.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8117867/10000000), (15174229/10000000), (807219/400000)⟩,
     ⟨(4656517/10000000), (495263/625000), (2709481/2500000)⟩],
    .empty⟩

theorem checked3834 : row3834.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3835 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2029851/2500000), (592031/400000), (2018811/1000000)⟩],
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

end Sharp.Seventeen.Projection

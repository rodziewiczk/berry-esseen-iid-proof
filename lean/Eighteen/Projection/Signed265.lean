module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10776859/10000000), (1224537/625000), (2794129/1000000)⟩],
    .empty⟩

theorem checked3710 : row3710.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2165871/2000000), (763547/400000), (13912203/5000000)⟩],
    .empty⟩

theorem checked3711 : row3711.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2177801/2000000), (2325161/1250000), (27688901/10000000)⟩],
    .empty⟩

theorem checked3712 : row3712.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10901211/10000000), (18083299/10000000), (27491479/10000000)⟩],
    .empty⟩

theorem checked3713 : row3713.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10895807/10000000), (2195617/1250000), (27259049/10000000)⟩],
    .empty⟩

theorem checked3714 : row3714.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10896943/10000000), (8535189/5000000), (1080511/400000)⟩],
    .empty⟩

theorem checked3715 : row3715.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2170607/2000000), (4137477/2500000), (1068503/400000)⟩],
    .empty⟩

theorem checked3716 : row3716.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10763497/10000000), (16004103/10000000), (26359849/10000000)⟩],
    .empty⟩

theorem checked3717 : row3717.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10681473/10000000), (24222/15625), (6499549/2500000)⟩],
    .empty⟩

theorem checked3718 : row3718.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10583153/10000000), (15002379/10000000), (2560969/1000000)⟩],
    .empty⟩

theorem checked3719 : row3719.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088399/2000000), (7240207/5000000), (629361/250000)⟩],
    .empty⟩

theorem checked3720 : row3720.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2062113/2000000), (13985227/10000000), (24734703/10000000)⟩],
    .empty⟩

theorem checked3721 : row3721.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013859/1000000), (3367497/2500000), (24251669/10000000)⟩],
    .empty⟩

theorem checked3722 : row3722.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4860823/5000000), (12959463/10000000), (23239913/10000000)⟩],
    .empty⟩

theorem checked3723 : row3723.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed265 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3710, checked3710⟩
  | ⟨1, _⟩ => ⟨row3711, checked3711⟩
  | ⟨2, _⟩ => ⟨row3712, checked3712⟩
  | ⟨3, _⟩ => ⟨row3713, checked3713⟩
  | ⟨4, _⟩ => ⟨row3714, checked3714⟩
  | ⟨5, _⟩ => ⟨row3715, checked3715⟩
  | ⟨6, _⟩ => ⟨row3716, checked3716⟩
  | ⟨7, _⟩ => ⟨row3717, checked3717⟩
  | ⟨8, _⟩ => ⟨row3718, checked3718⟩
  | ⟨9, _⟩ => ⟨row3719, checked3719⟩
  | ⟨10, _⟩ => ⟨row3720, checked3720⟩
  | ⟨11, _⟩ => ⟨row3721, checked3721⟩
  | ⟨12, _⟩ => ⟨row3722, checked3722⟩
  | ⟨13, _⟩ => ⟨row3723, checked3723⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15676347/10000000), (20050431/10000000), (15850471/5000000)⟩],
    .empty⟩

theorem checked3682 : row3682.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7837339/5000000), (4891179/2500000), (3143399/1000000)⟩],
    .empty⟩

theorem checked3683 : row3683.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15690397/10000000), (2388519/1250000), (31162193/10000000)⟩],
    .empty⟩

theorem checked3684 : row3684.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15641609/10000000), (9308497/5000000), (30834043/10000000)⟩],
    .empty⟩

theorem checked3685 : row3685.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7787997/5000000), (18128903/10000000), (15240829/5000000)⟩],
    .empty⟩

theorem checked3686 : row3686.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15448247/10000000), (3521803/2000000), (6015501/2000000)⟩],
    .empty⟩

theorem checked3687 : row3687.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15342459/10000000), (3424519/2000000), (29675801/10000000)⟩],
    .empty⟩

theorem checked3688 : row3688.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1901731/1250000), (1663497/1000000), (5849807/2000000)⟩],
    .empty⟩

theorem checked3689 : row3689.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3006671/2000000), (16135909/10000000), (28779871/10000000)⟩],
    .empty⟩

theorem checked3690 : row3690.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14868691/10000000), (15669563/10000000), (88473/31250)⟩,
     ⟨(2466763/2500000), (5328301/5000000), (17442353/10000000)⟩],
    .empty⟩

theorem checked3691 : row3691.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14651481/10000000), (189743/125000), (6950349/2500000)⟩,
     ⟨(9756439/10000000), (2581937/2500000), (3417979/2000000)⟩],
    .empty⟩

theorem checked3692 : row3692.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14421833/10000000), (7347539/5000000), (42618/15625)⟩,
     ⟨(1204549/1250000), (250029/250000), (16721391/10000000)⟩],
    .empty⟩

theorem checked3693 : row3693.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14149423/10000000), (14208919/10000000), (26692769/10000000)⟩,
     ⟨(4747629/5000000), (2418717/2500000), (4076053/2500000)⟩],
    .empty⟩

theorem checked3694 : row3694.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3695 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(13530973/10000000), (13720333/10000000), (5103101/2000000)⟩],
    .empty⟩

theorem checked3695 : row3695.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed263 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3682, checked3682⟩
  | ⟨1, _⟩ => ⟨row3683, checked3683⟩
  | ⟨2, _⟩ => ⟨row3684, checked3684⟩
  | ⟨3, _⟩ => ⟨row3685, checked3685⟩
  | ⟨4, _⟩ => ⟨row3686, checked3686⟩
  | ⟨5, _⟩ => ⟨row3687, checked3687⟩
  | ⟨6, _⟩ => ⟨row3688, checked3688⟩
  | ⟨7, _⟩ => ⟨row3689, checked3689⟩
  | ⟨8, _⟩ => ⟨row3690, checked3690⟩
  | ⟨9, _⟩ => ⟨row3691, checked3691⟩
  | ⟨10, _⟩ => ⟨row3692, checked3692⟩
  | ⟨11, _⟩ => ⟨row3693, checked3693⟩
  | ⟨12, _⟩ => ⟨row3694, checked3694⟩
  | ⟨13, _⟩ => ⟨row3695, checked3695⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12533039/10000000), (1956279/1000000), (782247/250000)⟩],
    .empty⟩

theorem checked3682 : row3682.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(250727/200000), (19085481/10000000), (15515759/5000000)⟩],
    .empty⟩

theorem checked3683 : row3683.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12548017/10000000), (9316069/5000000), (15381771/5000000)⟩],
    .empty⟩

theorem checked3684 : row3684.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(195529/156250), (4537681/2500000), (30444501/10000000)⟩],
    .empty⟩

theorem checked3685 : row3685.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3116011/2500000), (4417689/2500000), (15049793/5000000)⟩],
    .empty⟩

theorem checked3686 : row3686.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6185037/5000000), (4291299/2500000), (7426971/2500000)⟩],
    .empty⟩

theorem checked3687 : row3687.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12286879/10000000), (16686703/10000000), (7328231/2500000)⟩],
    .empty⟩

theorem checked3688 : row3688.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2437247/2000000), (8108849/5000000), (14446851/5000000)⟩],
    .empty⟩

theorem checked3689 : row3689.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12046721/10000000), (393413/250000), (7108667/2500000)⟩],
    .empty⟩

theorem checked3690 : row3690.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2383219/2000000), (15278881/10000000), (27973049/10000000)⟩],
    .empty⟩

theorem checked3691 : row3691.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2936819/2500000), (14801759/10000000), (858547/312500)⟩],
    .empty⟩

theorem checked3692 : row3692.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11566759/10000000), (3582291/2500000), (842399/312500)⟩],
    .empty⟩

theorem checked3693 : row3693.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11356377/10000000), (3464923/2500000), (26386917/10000000)⟩],
    .empty⟩

theorem checked3694 : row3694.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10865997/10000000), (334843/250000), (6306069/2500000)⟩],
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

end Sharp.Eighteen.Projection

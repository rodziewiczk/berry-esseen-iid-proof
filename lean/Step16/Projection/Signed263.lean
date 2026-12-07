module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7230543/5000000), (19859403/10000000), (15769807/5000000)⟩],
    .empty⟩

theorem checked3682 : row3682.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14461581/10000000), (19376917/10000000), (15637991/5000000)⟩],
    .empty⟩

theorem checked3683 : row3683.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7237853/5000000), (3784323/2000000), (31005683/10000000)⟩],
    .empty⟩

theorem checked3684 : row3684.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14432851/10000000), (18434227/10000000), (15340537/5000000)⟩],
    .empty⟩

theorem checked3685 : row3685.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14373467/10000000), (4487313/2500000), (30331571/10000000)⟩],
    .empty⟩

theorem checked3686 : row3686.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2851839/2000000), (17434871/10000000), (29932231/10000000)⟩],
    .empty⟩

theorem checked3687 : row3687.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3540547/2500000), (4237873/2500000), (29533127/10000000)⟩],
    .empty⟩

theorem checked3688 : row3688.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7022257/5000000), (16467549/10000000), (14554647/5000000)⟩],
    .empty⟩

theorem checked3689 : row3689.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2776011/2000000), (7989453/5000000), (14322009/5000000)⟩],
    .empty⟩

theorem checked3690 : row3690.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13728607/10000000), (3878983/2500000), (28178187/10000000)⟩],
    .empty⟩

theorem checked3691 : row3691.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6765167/5000000), (15030813/10000000), (3459031/1250000)⟩],
    .empty⟩

theorem checked3692 : row3692.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13319773/10000000), (14550949/10000000), (6787469/2500000)⟩],
    .empty⟩

theorem checked3693 : row3693.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2614959/2000000), (3518417/2500000), (13287093/5000000)⟩],
    .empty⟩

theorem checked3694 : row3694.check Seed.band08.val.rho (Seed.band08.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12502187/10000000), (33977/25000), (25400003/10000000)⟩],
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

end Sharp.Step16.Projection

module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(741723/2000000), (13501307/10000000), (7017883/5000000)⟩],
    .empty⟩

theorem checked602 : row602.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3717933/10000000), (536703/400000), (14069007/10000000)⟩],
    .empty⟩

theorem checked603 : row603.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(745309/2000000), (6629137/5000000), (2819613/2000000)⟩],
    .empty⟩

theorem checked604 : row604.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1867209/5000000), (13098831/10000000), (3530741/2500000)⟩],
    .empty⟩

theorem checked605 : row605.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1870761/5000000), (3234819/2500000), (883983/625000)⟩],
    .empty⟩

theorem checked606 : row606.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3719771/10000000), (12739267/10000000), (7060839/5000000)⟩],
    .empty⟩

theorem checked607 : row607.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(745051/2000000), (12579501/10000000), (3533599/2500000)⟩],
    .empty⟩

theorem checked608 : row608.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(932473/2500000), (1241971/1000000), (7071531/5000000)⟩],
    .empty⟩

theorem checked609 : row609.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(186683/500000), (3064981/2500000), (3536927/2500000)⟩],
    .empty⟩

theorem checked610 : row610.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3736539/10000000), (12100173/10000000), (884273/625000)⟩,
     ⟨(496991/2000000), (839551/1250000), (1670721/2000000)⟩],
    .empty⟩

theorem checked611 : row611.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(233657/625000), (1492561/1250000), (3536269/2500000)⟩,
     ⟨(309731/1250000), (6623627/10000000), (1667733/2000000)⟩],
    .empty⟩

theorem checked612 : row612.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1869781/5000000), (117809/100000), (1413787/1000000)⟩,
     ⟨(308789/1250000), (6530703/10000000), (8321607/10000000)⟩],
    .empty⟩

theorem checked613 : row613.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(934919/2500000), (5811257/5000000), (2825357/2000000)⟩,
     ⟨(615637/2500000), (804709/1250000), (4151829/5000000)⟩],
    .empty⟩

theorem checked614 : row614.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3696179/10000000), (2860189/2500000), (2798293/2000000)⟩,
     ⟨(122191/500000), (3170071/5000000), (4111111/5000000)⟩],
    .empty⟩

theorem checked615 : row615.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed043 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row602, checked602⟩
  | ⟨1, _⟩ => ⟨row603, checked603⟩
  | ⟨2, _⟩ => ⟨row604, checked604⟩
  | ⟨3, _⟩ => ⟨row605, checked605⟩
  | ⟨4, _⟩ => ⟨row606, checked606⟩
  | ⟨5, _⟩ => ⟨row607, checked607⟩
  | ⟨6, _⟩ => ⟨row608, checked608⟩
  | ⟨7, _⟩ => ⟨row609, checked609⟩
  | ⟨8, _⟩ => ⟨row610, checked610⟩
  | ⟨9, _⟩ => ⟨row611, checked611⟩
  | ⟨10, _⟩ => ⟨row612, checked612⟩
  | ⟨11, _⟩ => ⟨row613, checked613⟩
  | ⟨12, _⟩ => ⟨row614, checked614⟩
  | ⟨13, _⟩ => ⟨row615, checked615⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

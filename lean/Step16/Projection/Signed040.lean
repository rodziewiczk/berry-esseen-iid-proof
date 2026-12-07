module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(456109/1000000), (3409441/2500000), (16182517/10000000)⟩],
    .empty⟩

theorem checked560 : row560.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2284717/5000000), (6786721/5000000), (2024541/1250000)⟩],
    .empty⟩

theorem checked561 : row561.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4548993/10000000), (13394741/10000000), (16170853/10000000)⟩],
    .empty⟩

theorem checked562 : row562.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2277933/5000000), (13254639/10000000), (16178123/10000000)⟩],
    .empty⟩

theorem checked563 : row563.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2280989/5000000), (3278641/2500000), (8091049/5000000)⟩],
    .empty⟩

theorem checked564 : row564.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(913463/2000000), (2594907/2000000), (2022851/1250000)⟩],
    .empty⟩

theorem checked565 : row565.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4571863/10000000), (12834573/10000000), (8090141/5000000)⟩],
    .empty⟩

theorem checked566 : row566.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4575611/10000000), (6347349/5000000), (16174549/10000000)⟩],
    .empty⟩

theorem checked567 : row567.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4578547/10000000), (12554931/10000000), (16165639/10000000)⟩],
    .empty⟩

theorem checked568 : row568.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(229033/500000), (12415293/10000000), (16153583/10000000)⟩,
     ⟨(6367/20000), (7346893/10000000), (241337/250000)⟩],
    .empty⟩

theorem checked569 : row569.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4560977/10000000), (12246701/10000000), (16112111/10000000)⟩,
     ⟨(198571/625000), (907957/1250000), (9635061/10000000)⟩],
    .empty⟩

theorem checked570 : row570.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4561421/10000000), (3026961/2500000), (8046961/5000000)⟩,
     ⟨(3171067/10000000), (1436469/2000000), (9619029/10000000)⟩],
    .empty⟩

theorem checked571 : row571.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4561019/10000000), (1496839/1250000), (8036339/5000000)⟩,
     ⟨(1582307/5000000), (3550471/5000000), (4800653/5000000)⟩],
    .empty⟩

theorem checked572 : row572.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4530303/10000000), (2960431/2500000), (15934341/10000000)⟩,
     ⟨(1571823/5000000), (876977/1250000), (9508503/10000000)⟩],
    .empty⟩

theorem checked573 : row573.check Seed.band01.val.rho (Seed.band01.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed040 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row560, checked560⟩
  | ⟨1, _⟩ => ⟨row561, checked561⟩
  | ⟨2, _⟩ => ⟨row562, checked562⟩
  | ⟨3, _⟩ => ⟨row563, checked563⟩
  | ⟨4, _⟩ => ⟨row564, checked564⟩
  | ⟨5, _⟩ => ⟨row565, checked565⟩
  | ⟨6, _⟩ => ⟨row566, checked566⟩
  | ⟨7, _⟩ => ⟨row567, checked567⟩
  | ⟨8, _⟩ => ⟨row568, checked568⟩
  | ⟨9, _⟩ => ⟨row569, checked569⟩
  | ⟨10, _⟩ => ⟨row570, checked570⟩
  | ⟨11, _⟩ => ⟨row571, checked571⟩
  | ⟨12, _⟩ => ⟨row572, checked572⟩
  | ⟨13, _⟩ => ⟨row573, checked573⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row14 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4721363/10000000), (2495313/2000000), (16915317/10000000)⟩],
    .empty⟩

theorem checked14 : row14.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row15 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1180569/2500000), (12471047/10000000), (4228333/2500000)⟩],
    .empty⟩

theorem checked15 : row15.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row16 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2361569/5000000), (498613/400000), (16911137/10000000)⟩],
    .empty⟩

theorem checked16 : row16.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row17 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4723949/10000000), (12459401/10000000), (4227183/2500000)⟩,
     ⟨(3513753/10000000), (7738167/10000000), (10327413/10000000)⟩],
    .empty⟩

theorem checked17 : row17.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row18 : ProjectionRecord :=
  ⟨.defect,
    [⟨(472471/1000000), (12453277/10000000), (16906117/10000000)⟩,
     ⟨(3514497/10000000), (7737269/10000000), (64597/62500)⟩],
    .empty⟩

theorem checked18 : row18.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row19 : ProjectionRecord :=
  ⟨.defect,
    [⟨(236271/500000), (6221591/5000000), (8451647/5000000)⟩,
     ⟨(1757617/5000000), (7734221/10000000), (5171769/5000000)⟩],
    .empty⟩

theorem checked19 : row19.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row20 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4726079/10000000), (12408999/10000000), (16900263/10000000)⟩,
     ⟨(703193/2000000), (7718193/10000000), (5175733/5000000)⟩],
    .empty⟩

theorem checked20 : row20.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row21 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4702313/10000000), (6169927/5000000), (16865419/10000000)⟩,
     ⟨(2197/6250), (1924723/2500000), (10353031/10000000)⟩],
    .empty⟩

theorem checked21 : row21.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row22 : ProjectionRecord :=
  ⟨.defect,
    [⟨(940409/2000000), (6152851/5000000), (16858527/10000000)⟩,
     ⟨(351551/1000000), (480169/625000), (2071693/2000000)⟩],
    .empty⟩

theorem checked22 : row22.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row23 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4694361/10000000), (6135783/5000000), (2102559/1250000)⟩,
     ⟨(702443/2000000), (1533089/2000000), (10343153/10000000)⟩],
    .empty⟩

theorem checked23 : row23.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row24 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4686623/10000000), (6118723/5000000), (1048887/625000)⟩,
     ⟨(3507889/10000000), (7648171/10000000), (5160907/5000000)⟩],
    .empty⟩

theorem checked24 : row24.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row25 : ProjectionRecord :=
  ⟨.defect,
    [⟨(467883/1000000), (12203343/10000000), (4185923/2500000)⟩,
     ⟨(700551/2000000), (7630881/10000000), (10295709/10000000)⟩],
    .empty⟩

theorem checked25 : row25.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row26 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4670983/10000000), (1521157/1250000), (8352487/5000000)⟩,
     ⟨(3497181/10000000), (152261/200000), (205379/200000)⟩],
    .empty⟩

theorem checked26 : row26.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row27 : ProjectionRecord :=
  ⟨.defect,
    [⟨(932617/2000000), (6067593/5000000), (8333021/5000000)⟩,
     ⟨(872661/2500000), (474637/625000), (5120133/5000000)⟩],
    .empty⟩

theorem checked27 : row27.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed001 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row14, checked14⟩
  | ⟨1, _⟩ => ⟨row15, checked15⟩
  | ⟨2, _⟩ => ⟨row16, checked16⟩
  | ⟨3, _⟩ => ⟨row17, checked17⟩
  | ⟨4, _⟩ => ⟨row18, checked18⟩
  | ⟨5, _⟩ => ⟨row19, checked19⟩
  | ⟨6, _⟩ => ⟨row20, checked20⟩
  | ⟨7, _⟩ => ⟨row21, checked21⟩
  | ⟨8, _⟩ => ⟨row22, checked22⟩
  | ⟨9, _⟩ => ⟨row23, checked23⟩
  | ⟨10, _⟩ => ⟨row24, checked24⟩
  | ⟨11, _⟩ => ⟨row25, checked25⟩
  | ⟨12, _⟩ => ⟨row26, checked26⟩
  | ⟨13, _⟩ => ⟨row27, checked27⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection

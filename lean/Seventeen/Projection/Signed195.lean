module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13583803/10000000), (1731249/1000000), (8322063/2500000)⟩],
    .empty⟩

theorem checked2730 : row2730.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3381609/2500000), (4274369/2500000), (8259391/2500000)⟩],
    .empty⟩

theorem checked2731 : row2731.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2695141/2000000), (16835917/10000000), (6557719/2000000)⟩],
    .empty⟩

theorem checked2732 : row2732.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2688721/2000000), (16598233/10000000), (6510153/2000000)⟩],
    .empty⟩

theorem checked2733 : row2733.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13382567/10000000), (16338071/10000000), (32287157/10000000)⟩],
    .empty⟩

theorem checked2734 : row2734.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6649651/5000000), (642721/400000), (16001629/5000000)⟩],
    .empty⟩

theorem checked2735 : row2735.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2645713/2000000), (15819569/10000000), (31726157/10000000)⟩],
    .empty⟩

theorem checked2736 : row2736.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3284271/2500000), (15557107/10000000), (3928777/1250000)⟩],
    .empty⟩

theorem checked2737 : row2737.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13057083/10000000), (3062097/2000000), (31140461/10000000)⟩],
    .empty⟩

theorem checked2738 : row2738.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(103781/80000), (1506487/1000000), (7711169/2500000)⟩],
    .empty⟩

theorem checked2739 : row2739.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(201079/156250), (14806753/10000000), (7632919/2500000)⟩],
    .empty⟩

theorem checked2740 : row2740.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2555213/2000000), (14563413/10000000), (30224433/10000000)⟩],
    .empty⟩

theorem checked2741 : row2741.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2519619/2000000), (14308939/10000000), (743951/250000)⟩],
    .empty⟩

theorem checked2742 : row2742.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6162483/5000000), (14068159/10000000), (29069129/10000000)⟩],
    .empty⟩

theorem checked2743 : row2743.check Seed.band06.val.rho (Seed.band06.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed195 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2730, checked2730⟩
  | ⟨1, _⟩ => ⟨row2731, checked2731⟩
  | ⟨2, _⟩ => ⟨row2732, checked2732⟩
  | ⟨3, _⟩ => ⟨row2733, checked2733⟩
  | ⟨4, _⟩ => ⟨row2734, checked2734⟩
  | ⟨5, _⟩ => ⟨row2735, checked2735⟩
  | ⟨6, _⟩ => ⟨row2736, checked2736⟩
  | ⟨7, _⟩ => ⟨row2737, checked2737⟩
  | ⟨8, _⟩ => ⟨row2738, checked2738⟩
  | ⟨9, _⟩ => ⟨row2739, checked2739⟩
  | ⟨10, _⟩ => ⟨row2740, checked2740⟩
  | ⟨11, _⟩ => ⟨row2741, checked2741⟩
  | ⟨12, _⟩ => ⟨row2742, checked2742⟩
  | ⟨13, _⟩ => ⟨row2743, checked2743⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection

module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6146921/10000000), (18254263/10000000), (1740019/1250000)⟩],
    .empty⟩

theorem checked2954 : row2954.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3083329/5000000), (18166129/10000000), (7102071/5000000)⟩],
    .empty⟩

theorem checked2955 : row2955.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1529283/2500000), (17838153/10000000), (14486951/10000000)⟩],
    .empty⟩

theorem checked2956 : row2956.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1222423/2000000), (17646783/10000000), (7433487/5000000)⟩],
    .empty⟩

theorem checked2957 : row2957.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3055603/5000000), (8768897/5000000), (15303207/10000000)⟩],
    .empty⟩

theorem checked2958 : row2958.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6111099/10000000), (1741853/1000000), (3144851/2000000)⟩],
    .empty⟩

theorem checked2959 : row2959.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3051233/5000000), (2159933/1250000), (251853/156250)⟩],
    .empty⟩

theorem checked2960 : row2960.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6066063/10000000), (17100871/10000000), (8232503/5000000)⟩],
    .empty⟩

theorem checked2961 : row2961.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302513/500000), (16932203/10000000), (4203211/2500000)⟩,
     ⟨(4047373/10000000), (4592443/5000000), (2030971/2000000)⟩],
    .empty⟩

theorem checked2962 : row2962.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6093337/10000000), (1672349/1000000), (17110479/10000000)⟩,
     ⟨(164469/400000), (9003867/10000000), (5150753/5000000)⟩],
    .empty⟩

theorem checked2963 : row2963.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1547711/2500000), (16500331/10000000), (8691411/5000000)⟩,
     ⟨(828307/2000000), (8826589/10000000), (5149511/5000000)⟩],
    .empty⟩

theorem checked2964 : row2964.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6281801/10000000), (8131607/5000000), (1762931/1000000)⟩,
     ⟨(4166129/10000000), (345783/400000), (2055667/2000000)⟩],
    .empty⟩

theorem checked2965 : row2965.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6365557/10000000), (16012667/10000000), (17849467/10000000)⟩,
     ⟨(261617/625000), (528673/625000), (10239361/10000000)⟩],
    .empty⟩

theorem checked2966 : row2966.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2967 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3209393/5000000), (787463/500000), (8985983/5000000)⟩,
     ⟨(834831/2000000), (4133061/5000000), (5033707/5000000)⟩],
    .empty⟩

theorem checked2967 : row2967.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed211 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2954, checked2954⟩
  | ⟨1, _⟩ => ⟨row2955, checked2955⟩
  | ⟨2, _⟩ => ⟨row2956, checked2956⟩
  | ⟨3, _⟩ => ⟨row2957, checked2957⟩
  | ⟨4, _⟩ => ⟨row2958, checked2958⟩
  | ⟨5, _⟩ => ⟨row2959, checked2959⟩
  | ⟨6, _⟩ => ⟨row2960, checked2960⟩
  | ⟨7, _⟩ => ⟨row2961, checked2961⟩
  | ⟨8, _⟩ => ⟨row2962, checked2962⟩
  | ⟨9, _⟩ => ⟨row2963, checked2963⟩
  | ⟨10, _⟩ => ⟨row2964, checked2964⟩
  | ⟨11, _⟩ => ⟨row2965, checked2965⟩
  | ⟨12, _⟩ => ⟨row2966, checked2966⟩
  | ⟨13, _⟩ => ⟨row2967, checked2967⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection

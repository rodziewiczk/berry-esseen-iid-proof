module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7159371/10000000), (18470571/10000000), (565939/400000)⟩],
    .empty⟩

theorem checked2954 : row2954.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7185063/10000000), (1838331/1000000), (7218911/5000000)⟩],
    .empty⟩

theorem checked2955 : row2955.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1783571/2500000), (902949/500000), (920311/625000)⟩],
    .empty⟩

theorem checked2956 : row2956.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3565933/5000000), (8934917/5000000), (7552223/5000000)⟩],
    .empty⟩

theorem checked2957 : row2957.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7134623/10000000), (17764377/10000000), (15541531/10000000)⟩],
    .empty⟩

theorem checked2958 : row2958.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3575469/5000000), (1765989/1000000), (7987547/5000000)⟩,
     ⟨(2237907/5000000), (4971891/5000000), (1946617/2000000)⟩],
    .empty⟩

theorem checked2959 : row2959.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3572089/5000000), (8761883/5000000), (16369423/10000000)⟩,
     ⟨(2262317/5000000), (9762513/10000000), (2516163/2500000)⟩],
    .empty⟩

theorem checked2960 : row2960.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7103377/10000000), (17346181/10000000), (16713887/10000000)⟩,
     ⟨(461661/1000000), (9572123/10000000), (10288631/10000000)⟩],
    .empty⟩

theorem checked2961 : row2961.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(886393/1250000), (17182921/10000000), (17064241/10000000)⟩,
     ⟨(4699489/10000000), (73282/78125), (10463029/10000000)⟩],
    .empty⟩

theorem checked2962 : row2962.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7136133/10000000), (1697529/1000000), (4340021/2500000)⟩,
     ⟨(4777441/10000000), (1839671/2000000), (2123587/2000000)⟩],
    .empty⟩

theorem checked2963 : row2963.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3623163/5000000), (8376619/5000000), (8815371/5000000)⟩,
     ⟨(1204287/2500000), (2255453/2500000), (5315341/5000000)⟩],
    .empty⟩

theorem checked2964 : row2964.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7349113/10000000), (16517243/10000000), (8937829/5000000)⟩,
     ⟨(1212667/2500000), (8839877/10000000), (2125131/2000000)⟩,
     ⟨(58763/125000), (4238587/5000000), (1241957/1250000)⟩],
    .empty⟩

theorem checked2965 : row2965.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2966 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7443759/10000000), (1016739/625000), (18094361/10000000)⟩,
     ⟨(2439399/5000000), (8653849/10000000), (1325399/1250000)⟩],
    .empty⟩

theorem checked2966 : row2966.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2967 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7503947/10000000), (16005543/10000000), (4553983/2500000)⟩,
     ⟨(966823/2000000), (2114913/2500000), (1289761/1250000)⟩],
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

end Sharp.Step16.Projection

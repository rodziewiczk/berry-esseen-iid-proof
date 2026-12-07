module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1884831/2500000), (18708169/10000000), (2745697/2000000)⟩],
    .empty⟩

theorem checked2968 : row2968.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row2969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(762881/1000000), (9356011/5000000), (1756697/1250000)⟩],
    .empty⟩

theorem checked2969 : row2969.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row2970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1528649/2000000), (9318681/5000000), (7250143/5000000)⟩],
    .empty⟩

theorem checked2970 : row2970.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row2971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1539683/2000000), (9297031/5000000), (14994713/10000000)⟩,
     ⟨(1242053/2500000), (5407747/5000000), (1873121/2000000)⟩],
    .empty⟩

theorem checked2971 : row2971.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row2972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3850853/5000000), (18495647/10000000), (15428873/10000000)⟩,
     ⟨(4966041/10000000), (10653547/10000000), (2431459/2500000)⟩],
    .empty⟩

theorem checked2972 : row2972.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row2973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1917937/2500000), (18358147/10000000), (15818971/10000000)⟩,
     ⟨(124043/250000), (2620321/2500000), (10063573/10000000)⟩],
    .empty⟩

theorem checked2973 : row2973.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row2974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1536579/2000000), (18245347/10000000), (8115731/5000000)⟩,
     ⟨(2480551/5000000), (644297/625000), (10396471/10000000)⟩],
    .empty⟩

theorem checked2974 : row2974.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row2975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3835599/5000000), (9051181/5000000), (16606589/10000000)⟩,
     ⟨(5065663/10000000), (506367/500000), (5333149/5000000)⟩],
    .empty⟩

theorem checked2975 : row2975.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row2976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7658777/10000000), (3589633/2000000), (16963163/10000000)⟩,
     ⟨(515213/1000000), (4970481/5000000), (10846617/10000000)⟩],
    .empty⟩

theorem checked2976 : row2976.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row2977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1902237/2500000), (8875573/5000000), (8633981/5000000)⟩,
     ⟨(5237009/10000000), (1218349/1250000), (5504173/5000000)⟩,
     ⟨(5088093/10000000), (9374267/10000000), (10341713/10000000)⟩],
    .empty⟩

theorem checked2977 : row2977.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row2978 : ProjectionRecord :=
  ⟨.live,
    [⟨(3777649/5000000), (2192509/1250000), (3509943/2000000)⟩,
     ⟨(5273637/10000000), (4773961/5000000), (10998517/10000000)⟩,
     ⟨(5121857/10000000), (9192539/10000000), (10334211/10000000)⟩,
     ⟨(2556693/5000000), (4583793/5000000), (2058523/2000000)⟩,
     ⟨(1278229/2500000), (1833227/2000000), (2058051/2000000)⟩,
     ⟨(511289/1000000), (4583027/5000000), (2572531/2500000)⟩,
     ⟨(639111/1250000), (183321/200000), (2572529/2500000)⟩,
     ⟨(639111/1250000), (9166049/10000000), (2572529/2500000)⟩],
    .live ⟨⟨(76390524190352230719/175460858170000000000), (99070333979647769281/218324728540000000000)⟩, ⟨(17546085817/19906816318), (10916236427/9953408159)⟩, ⟨(639111/1250000), (9166049/10000000), (2572529/2500000)⟩⟩⟩

theorem checked2978 : row2978.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row2979 : ProjectionRecord :=
  ⟨.live,
    [⟨(478701/625000), (3468369/2000000), (3566801/2000000)⟩,
     ⟨(5311283/10000000), (9374347/10000000), (5501917/5000000)⟩,
     ⟨(5144431/10000000), (4504127/5000000), (2571573/2500000)⟩,
     ⟨(5134659/10000000), (44907/50000), (10239223/10000000)⟩,
     ⟨(5134091/10000000), (8979767/10000000), (1023643/1000000)⟩,
     ⟨(2567029/5000000), (8979671/10000000), (5118133/5000000)⟩,
     ⟨(641757/1250000), (4489833/5000000), (10236257/10000000)⟩,
     ⟨(641757/1250000), (1795933/2000000), (319883/312500)⟩],
    .live ⟨⟨(75120931810352230719/174191265790000000000), (99070333979647769281/217051767400000000000)⟩, ⟨(17419126579/19906816318), (10852588370/9953408159)⟩, ⟨(641757/1250000), (1795933/2000000), (319883/312500)⟩⟩⟩

theorem checked2979 : row2979.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row2980 : ProjectionRecord :=
  ⟨.live,
    [⟨(7756441/10000000), (8552021/5000000), (18067771/10000000)⟩,
     ⟨(5319301/10000000), (1839167/2000000), (10906397/10000000)⟩,
     ⟨(5160071/10000000), (4408587/5000000), (2553271/2500000)⟩,
     ⟨(1030067/2000000), (4395909/5000000), (10166603/10000000)⟩,
     ⟨(1029949/2000000), (351609/400000), (10163739/10000000)⟩,
     ⟨(5149709/10000000), (8790127/10000000), (2032713/2000000)⟩,
     ⟨(5149707/10000000), (8790121/10000000), (2032711/2000000)⟩,
     ⟨(5149707/10000000), (8790121/10000000), (5081777/5000000)⟩],
    .live ⟨⟨(73861738790352230719/172932072770000000000), (99070333979647769281/215789190140000000000)⟩, ⟨(17293207277/19906816318), (10789459507/9953408159)⟩, ⟨(5149707/10000000), (8790121/10000000), (5081777/5000000)⟩⟩⟩

theorem checked2980 : row2980.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row2981 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(782703/1000000), (16853527/10000000), (18223199/10000000)⟩,
     ⟨(656899/1250000), (2249843/2500000), (10583613/10000000)⟩,
     ⟨(1031721/2000000), (8614403/10000000), (10073297/10000000)⟩],
    .empty⟩

theorem checked2981 : row2981.check Seed.band06.val.rho (Seed.band06.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed212 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2968, checked2968⟩
  | ⟨1, _⟩ => ⟨row2969, checked2969⟩
  | ⟨2, _⟩ => ⟨row2970, checked2970⟩
  | ⟨3, _⟩ => ⟨row2971, checked2971⟩
  | ⟨4, _⟩ => ⟨row2972, checked2972⟩
  | ⟨5, _⟩ => ⟨row2973, checked2973⟩
  | ⟨6, _⟩ => ⟨row2974, checked2974⟩
  | ⟨7, _⟩ => ⟨row2975, checked2975⟩
  | ⟨8, _⟩ => ⟨row2976, checked2976⟩
  | ⟨9, _⟩ => ⟨row2977, checked2977⟩
  | ⟨10, _⟩ => ⟨row2978, checked2978⟩
  | ⟨11, _⟩ => ⟨row2979, checked2979⟩
  | ⟨12, _⟩ => ⟨row2980, checked2980⟩
  | ⟨13, _⟩ => ⟨row2981, checked2981⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
